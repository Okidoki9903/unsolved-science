# Exact Exponential Growth Rate of the Shortest String Not Specified by a Binary Regular Expression (`FORM-20050`, Open Problem 6)

## 1. Target Problem and Verbatim Primary Source

- **Catalog ID:** `FORM-20050` (`unsolvedscience.org`, Formal Sciences / Computer Science / Algorithms & Theory of Computation)
- **Primary Source:** K. Ellul, B. Krawetz, J. Shallit, and M.-w. Wang, *Regular Expressions: New Results and Open Problems*, Journal of Automata, Languages and Combinatorics **10** (2005), no. 4, 407–437 (DOI: `10.25596/jalc-2004-233`, Section 5, p. 434).
- **Verbatim Statement of Open Problem 6 (Ellul–Krawetz–Shallit–Wang 2005, p. 434):**

> **Open Problem 6** For a regular expression $E$ over $\{0, 1\}$, define
> $$\mathrm{lssns}(E) = \begin{cases} \min\{|x| : x \in \Sigma^* - L(E)\}, & \text{if } L(E) \ne \Sigma^*; \\ 0, & \text{if } L(E) = \Sigma^*. \end{cases}$$
> Define $h(n) = \max_{|\mathrm{alph}(E)| = n} \mathrm{lssns}(E)$. By Theorem 33 we know $h(n) > 2^{n/75}$ for all $n$ sufficiently large, and as above $h(n) \le 2^n$. Find a closed form for $h(n)$ or better upper and lower bounds.

Here $|\mathrm{alph}(E)|$ denotes the **alphabetic width** of a standard regular expression $E$ over $\Sigma = \{0, 1\}$, i.e., the total number of occurrences of alphabet symbols $0$ and $1$ in $E$ counted with multiplicity (while $\varepsilon$, $\emptyset$, parentheses, and the operators $+$, $\cdot$, $*$ contribute $0$ to $|\mathrm{alph}(E)|$; cf. Ellul–Krawetz–Shallit–Wang 2005, §1, p. 408 and §5, p. 434).

---

## 2. Seven-Layer Prior-Art Audit (Verified through December 2026)

1. **Local repository branches (`D:\conjectures_tmp\unsolved-science-fork`):** Checked `git branch --list`; zero branches target `FORM-20050`, Ellul–Krawetz–Shallit–Wang, or `lssns`.
2. **GitHub PRs on `Okidoki9903/unsolved-science`:**
   - Query `FORM-20050`: PRs `#1060` (closed) and `#3153` (closed) are `spec_audit` PRs only; zero solution PRs exist.
   - Author/keyword queries `Shallit`, `Ellul`, `Krawetz`, `lssns`: only `#1060` (spec_audit); zero solution PRs (`lssns`: 0 PRs).
3. **Verbatim primary source:** Downloaded directly from J. Shallit's UWaterloo homepage (`ellul-krawetz-shallit-wang-2005.pdf`, 31 pages) and verified exact wording, notation, and alphabetic-width conventions on pp. 431–434.
4. **arXiv API search (through December 2026):**
   - **Key related 2025 development:** O. Martynova and A. Okhotin, *From regular expressions to deterministic finite automata: $2^{\frac{n}{2} + \sqrt{n}(\log n)^{\Theta(1)}}$ states are necessary and sufficient* (`arXiv:2504.20555v1`, April 29, 2025), resolved **Open Problem 1** of Ellul–Krawetz–Shallit–Wang (2005) on worst-case RE-to-DFA state complexity. Their Theorem 1 proves that every regular expression of alphabetic width $n$ has an equivalent DFA with at most $2^{\frac{n}{2} + \left(\frac{\log_2 e}{2\sqrt{2}} + o(1)\right)\sqrt{n \ln n}}$ states, which immediately implies the same upper bound for $h(n)$. However, Martynova & Okhotin do **not** mention or address Open Problem 6 (`lssns`), and their lower-bound regex family $\alpha_{\pi_1,\dots,\pi_k} = (a(\beta_{\pi_1}\mid\cdots\mid\beta_{\pi_k})b)^*$ rejects the length-$1$ string $b$ (so $\mathrm{lssns} = 1$).
   - **Other checked arXiv works:** L. Alpoge, T. Ang, L. Schaeffer, and J. Shallit (`arXiv:1103.1622v2`, 2011) and J.-Y. Kao, N. Rampersad, and J. Shallit (`arXiv:0808.2417`, TCS 2009) study shortest words in intersections/NFAs but do not improve the $2^{n/75}$ lower bound for binary regular expressions.
5. **Zenodo (DataCite prefix `10.5281`):** Queried for `shortest string regular expression Shallit` and `Martynova Okhotin regular expression`; **0 matching records**.
6. **Web / Literature search:** Confirmed across TCS/automata literature through December 2026 that the classical Ellul–Krawetz–Shallit–Wang lower bound $h(n) > 2^{n/75}$ (exponent $1/75 \approx 0.01333$) has never been matched to the $2^{n/2}$ upper-bound exponent, nor has $\lim_{n\to\infty} \frac{\log_2 h(n)}{n}$ been determined.
7. **Conclusion:** No prior resolution of Open Problem 6 was found across arXiv, DataCite/Zenodo, and GitHub PRs (the full ~100-paper citation graph of Ellul et al. 2005 was not exhaustively enumerated).

---

## 3. Main Result

Define also the **singleton-complement** variant:
$$h_1(n) := \max\Big\{ |W| : \exists\text{ regular expression } E \text{ over } \{0,1\} \text{ with } |\mathrm{alph}(E)| = n \text{ and } \{0,1\}^* \setminus L(E) = \{W\} \Big\},$$
so trivially $h_1(n) \le h(n)$ for every $n \ge 1$.

**Main Theorem (Exact Exponential Growth Rate of $h(n)$ and $h_1(n)$).**
*For the binary alphabet $\Sigma = \{0, 1\}$, we have unconditionally for all sufficiently large $n \in \mathbb{N}$:*
$$2^{\frac{n}{2} - \left(\frac{1}{4} + o(1)\right)\frac{n \log_2 \log_2 n}{\log_2 n}} \;\le\; h_1(n) \;\le\; h(n) \;\le\; 2^{\frac{n}{2} + \left(\frac{\log_2 e}{2\sqrt{2}} + o(1)\right)\sqrt{n \ln n}}.$$
*In particular, the exact exponential growth constant of both $h(n)$ and $h_1(n)$ is*
$$\lim_{n \to \infty} \frac{\log_2 h_1(n)}{n} = \lim_{n \to \infty} \frac{\log_2 h(n)}{n} = \frac{1}{2}.$$

**Corollary (General Fixed Alphabets).**
*For any fixed finite alphabet $\Sigma$ with $|\Sigma| \ge 2$, let $h_\Sigma(n) = \max_{|\mathrm{alph}(E)| = n} \mathrm{lssns}_\Sigma(E)$. Combining our lower bound (augmented by $\Sigma^* (\Sigma \setminus \{0,1\}) \Sigma^*$, which adds $O(|\Sigma|)$ alphabetic symbols) with Martynova and Okhotin's general RE-to-DFA state upper bound (`arXiv:2504.20555`, Theorem 1) yields*
$$\lim_{n \to \infty} \frac{\log_2 h_\Sigma(n)}{n} = \frac{1}{2}.$$

### Proof Architecture Overview

1. **Part I (Self-Contained Upper Bound over $\{0, 1\}$, following Martynova–Okhotin 2025, §4):** Following the two-method Glushkov/unary-NFA architecture of Martynova and Okhotin (`arXiv:2504.20555`, §4), every binary regular expression $E$ with $n_0$ occurrences of $0$ and $n_1$ occurrences of $1$ ($n_0 + n_1 = n$, wlog $n_0 \le n_1$) compiles to a Glushkov position NFA whose non-initial states partition into $Q_0 \sqcup Q_1$ with every $a$-transition landing in $Q_a$. We give a completely self-contained, elementary proof (avoiding any reliance on Chrobak's 1986/2003 errata) via Schur's coin lemma and subset-chain monotonicity that any $m$-state unary NFA visits at most $10 m^3 + (m+1) g(m)$ distinct subsets along a unary trajectory, where $g(m)$ is Landau's function. Balancing the trivial bound $2^{n_1} + 2^{n_0}$ against the unary-trajectory bound $1 + 2^{n_0} + 2^{n_0}(10 n_1^3 + (n_1+1) g(n_1))$ yields the exact upper bound $2^{\frac{n}{2} + (\frac{\log_2 e}{2\sqrt{2}} + o(1))\sqrt{n \ln n}}$ (matching Martynova–Okhotin 2025, Theorem 1).
2. **Part II (Sharp Lower Bound $h_1(n) \ge 2^{\frac{n}{2} - (\frac{1}{4}+o(1))\frac{n\log_2\log_2 n}{\log_2 n}}$):** To eliminate the classical $75\times$ exponent loss and approach the optimal factor $2$ (i.e., exponent $1/2$), **every** non-local skip of length $\approx k$ must be collapsed into a **single** copy of $\Sigma^{L - 1 - b}$ (width $2k + O(1)$). We achieve this by combining four mechanisms:
   - **Constant-weight sub-blocks & revolving-door Hamiltonian cycles:** Partition each $k$-bit counter block into $s$ sub-blocks of even length $b \approx \log_2 n - 4\log_2\log_2 n$ and Hamming weight $b/2$. The revolving-door order $G(b, b/2)$ is a Hamiltonian *cycle* of length $M = \binom{b}{b/2}$ in the Johnson graph $J(b, b/2)$: every cyclic transition $g_i \to g_{(i+1)\bmod M}$ is a single $(0,1)\leftrightarrow(1,0)$ swap.
   - **Prefix-only cyclic LSB-first counter:** Stepping $s$-digit base-$M$ blocks in cyclic LSB-first order makes carry propagation depend *purely on the prefix* before the current sub-block (never on the suffix), allowing every transition check to sit to the *left* of the shared $\Sigma^{L-1-b}$.
   - **One-sided monotone weight checking:** Because every block has fixed Hamming weight $s b / 2$ and each advancing sub-block executes a single $(0,1)\leftrightarrow(1,0)$ swap, forbidding *only* $0 \to 1$ at non-rising positions and $1 \to 1$ at the falling position $q(u)$ forces $\mathrm{wt}(C_{t+1}) \le \mathrm{wt}(C_t)$ with equality if and only if $C_{t+1} = \mathrm{next}(C_t)$. Thus every forbidden pair ends in the *same* symbol `1`, factoring completely into one copy of $\Sigma^{L - 1 - b} \cdot 1$.
   - **CRT prime-moduli lower length enforcement + factored delimiter propagation:** Using delimiter $\# = 0^{b+1}$ flanked by `1`s (which never appears inside any concatenation of weight-$b/2$ sub-blocks), a $o(k)$-width CRT prime-moduli checker forces every block length to satisfy $|C_t|/b \ge s$, while delimiter propagation factored into the *same* $\Sigma^{L - 1 - b} \cdot 1$ forces $|C_t|/b \le s$. Together they lock every block to exact length $k = sb$ with zero $O(k)$ length-checking overhead.

---

## 4. Part I: Self-Contained Upper Bound on $h(n)$

Let $E$ be a regular expression over $\Sigma = \{0, 1\}$ with $|\mathrm{alph}(E)| = n \ge 1$ and $L(E) \ne \{0, 1\}^*$. Denote by $n_0$ and $n_1$ the multiplicities of $0$ and $1$ in $E$, so $n_0 + n_1 = n$. By symmetry between $0$ and $1$, assume $n_0 \le n_1$. If $n_0 = 0$, then $0 \notin L(E)$ and $\mathrm{lssns}(E) \le 1$. Assume henceforth that $n_0 \ge 1$ (hence $n \ge 2$).

### Lemma 1 (Glushkov Position Automaton)
*Every regular expression $E$ over $\{0, 1\}$ with $n_0$ occurrences of $0$ and $n_1$ occurrences of $1$ is accepted by an $\varepsilon$-free NFA $M = (Q, \{0, 1\}, \delta, q_{\mathrm{init}}, F)$ with $Q = \{q_{\mathrm{init}}\} \sqcup Q_0 \sqcup Q_1$, $|Q_0| = n_0$, $|Q_1| = n_1$, such that for every $q \in Q$:*
$$\delta(q, 0) \subseteq Q_0 \qquad \text{and} \qquad \delta(q, 1) \subseteq Q_1.$$

*Proof.* Standard Glushkov (1961) position automaton: label the $n = n_0 + n_1$ symbol occurrences of $E$ distinctly as $1, \dots, n$, letting $Q_a$ be the set of positions labeled $a \in \{0, 1\}$, plus a fresh non-returning start state $q_{\mathrm{init}}$. Transitions are $q_{\mathrm{init}} \xrightarrow{a} p$ for $p \in \mathrm{first}(E) \cap Q_a$, and $p \xrightarrow{a} p'$ for $p' \in \mathrm{follow}(p) \cap Q_a$; final states are $\mathrm{last}(E)$ (plus $q_{\mathrm{init}}$ iff $\varepsilon \in L(E)$). By construction every $a$-transition lands in $Q_a$. $\square$

### Lemma 2 (Schur's Elementary Coin Lemma)
*Let $S \subseteq \mathbb{Z}_{\ge 1}$ be closed under addition with $d = \gcd(S)$. If there exists a finite subset $B \subseteq S \cap [1, M]$ with $\gcd(B) = d$, then every integer multiple of $d$ that is at least $M^2$ belongs to $S$.*

*Proof.* Dividing all elements by $d$, assume $d = 1$ and $B = \{b_1, \dots, b_t\} \subseteq [1, M/d]$ with $\gcd(B) = 1$. Set $A_r = \{ \sum_{j=1}^t c_j b_j \bmod b_1 : c_j \in \mathbb{Z}_{\ge 0},\; \sum_{j=1}^t c_j \le r \} \subseteq \mathbb{Z}/b_1\mathbb{Z}$. Clearly $A_0 = \{0\}$ and $A_r \subseteq A_{r+1}$. If $A_{r+1} = A_r$, then $A_r$ is closed under addition of every $b_j \bmod b_1$; since $\gcd(b_1, \dots, b_t) = 1$, the subgroup generated by $B \bmod b_1$ is all of $\mathbb{Z}/b_1\mathbb{Z}$, so $A_r = \mathbb{Z}/b_1\mathbb{Z}$. Hence $|A_r|$ strictly increases until it reaches $b_1$, which occurs by $r = b_1 - 1$. Therefore every residue class modulo $b_1$ has a representative in $S/d$ that is a sum of at most $b_1 - 1$ elements of $B$, hence of magnitude at most $(b_1 - 1)(M/d) < (M/d)^2$. Adding nonnegative multiples of $b_1$ represents every integer $\ge (M/d)^2$; multiplying back by $d$, every multiple of $d$ that is $\ge M^2/d$ (in particular $\ge M^2$) lies in $S$. $\square$

### Lemma 3 (Self-Contained Unary NFA Subset-Trajectory Bound)
*Let $G = (V, E)$ be a directed graph on $|V| = m \ge 1$ vertices and let $T \subseteq V$. For each $k \ge 0$, define $R_k = \{v \in V : \exists\text{ directed walk of length } k \text{ in } G \text{ from some } u \in T \text{ to } v\}$. Then*
$$\big|\{R_k : k \ge 0\}\big| \;\le\; 10 m^3 + (m + 1) g(m),$$
*where $g(m) = \max\{\mathrm{lcm}(d_1, \dots, d_r) : d_i \ge 1,\; \sum_{i=1}^r d_i \le m\}$ is Landau's function.*

*Proof.* Decompose $G$ into strongly connected components (SCCs) $C_1, \dots, C_r$ of sizes $c_1, \dots, c_r$ ($\sum c_i = m$). Call an SCC *nontrivial* if it contains at least one directed edge. For each nontrivial SCC $C_i$, let $d_i$ be the $\gcd$ of the lengths of all directed cycles in $C_i$. Because $C_i$ contains a simple cycle of length at most $c_i$, we have $1 \le d_i \le c_i$. Let $P = \mathrm{lcm}\{d_i : C_i \text{ nontrivial}\}$ (with $P = 1$ if no SCC is nontrivial). Then $\sum_{C_i \text{ nontrivial}} d_i \le \sum_{i=1}^r c_i = m$, so $P \le g(m)$.

Fix a nontrivial SCC $C_i$ and any vertex $x \in C_i$, and let $S_x \subseteq \mathbb{Z}_{\ge 1}$ be the additive semigroup of lengths of nonempty closed walks from $x$ to $x$ in $C_i$. For any simple cycle $Z$ in $C_i$ (length $|Z| \le c_i$), pick $z \in Z$ and shortest paths $P_{xz}$ ($x \to z$) and $P_{zx}$ ($z \to x$) in $C_i$, each of length at most $c_i - 1$. Both $\ell_a = |P_{xz}| + |P_{zx}| \le 2c_i - 2$ (if $x \ne z$; or just $|Z|$ if $x = z$) and $\ell_b = \ell_a + |Z| \le 3c_i - 2$ belong to $S_x \cap [1, 3c_i]$, and $\ell_b - \ell_a = |Z|$. Hence $\gcd(S_x \cap [1, 3c_i])$ divides the length of every simple cycle in $C_i$, and therefore equals $d_i$ (as every closed walk decomposes into simple cycles). By Lemma 2 with $M = 3c_i$, every multiple of $d_i$ that is $\ge 9c_i^2$ lies in $S_x$.

Next, for any two vertices $x, y \in C_i$, let $P_{xy}$ be a shortest path in $C_i$ from $x$ to $y$ ($|P_{xy}| \le c_i - 1$) and $Q$ a shortest path from $y$ to $x$. For any walk $W_i$ in $C_i$ from $x$ to $y$, both $W_i Q$ and $P_{xy} Q$ are closed walks at $x$, so $d_i \mid (|W_i| - |P_{xy}|)$. Thus whenever $|W_i| \ge 9c_i^2 + c_i$, the integer $|W_i| + P - |P_{xy}|$ is divisible by $d_i$ (since $d_i \mid P$) and exceeds $9c_i^2$, so it belongs to $S_x$. Prepending a closed walk at $x$ of length $|W_i| + P - |P_{xy}|$ to $P_{xy}$ yields a walk in $C_i$ from $x$ to $y$ of length $|W_i| + P$.

Now let $k \ge 10 m^3$ and $v \in R_k$, witnessed by a walk $W$ of length $k$ from $u \in T$ to $v$. Because the condensation graph of SCCs is a DAG on at most $m$ vertices, $W$ visits each SCC at most once as a contiguous subwalk, with at most $m - 1$ edges between distinct SCCs. By pigeonhole over the at most $m$ visited SCCs, some visited SCC $C_i$ receives a contiguous subwalk $W_i$ of length
$$|W_i| \ge \frac{k - (m - 1)}{m} \ge 10 m^2 - 1 + \frac{1}{m}.$$
Since $|W_i|$ is an integer and $c_i \le m$, we have $|W_i| \ge 10 m^2 \ge 9c_i^2 + c_i$ (and in particular $|W_i| \ge 10$, so $C_i$ is nontrivial). Replacing $W_i$ by a walk in $C_i$ between the same endpoints of length $|W_i| + P$ yields a walk of length $k + P$ from $u$ to $v$. Hence $v \in R_{k+P}$.

Thus $R_k \subseteq R_{k + P}$ for all $k \ge 10 m^3$. For each residue class $r \in \{0, 1, \dots, P - 1\}$, the chain $R_{10m^3 + r} \subseteq R_{10m^3 + r + P} \subseteq R_{10m^3 + r + 2P} \subseteq \cdots$ is a weakly increasing chain of subsets of the $m$-element set $V$, so it contains at most $m + 1$ distinct subsets. Summing over all $P$ residue classes and adding the at most $10 m^3$ indices $k < 10 m^3$ gives $|\{R_k : k \ge 0\}| \le 10 m^3 + (m + 1) P \le 10 m^3 + (m + 1) g(m)$. $\square$

### Theorem 1 (Upper Bound on $h(n)$)
*For every $n \ge 2$ and every regular expression $E$ over $\{0, 1\}$ with $|\mathrm{alph}(E)| = n$, the Glushkov subset DFA $D$ for $E$ has at most $S(n)$ reachable states, where*
$$h(n) \;\le\; S(n) - 1 \;\le\; 2^{\frac{n}{2} + \left(\frac{\log_2 e}{2\sqrt{2}} + o(1)\right)\sqrt{n \ln n}}.$$

*Proof.* Let $M = (\{q_{\mathrm{init}}\} \sqcup Q_0 \sqcup Q_1, \{0, 1\}, \delta, q_{\mathrm{init}}, F)$ be the Glushkov NFA of Lemma 1, with $1 \le n_0 \le n_1$ and $n_0 + n_1 = n$. Every reachable state $R$ of the subset DFA $D$ is reached by some $w \in \{0, 1\}^*$:
- If $w = \varepsilon$, then $R = \{q_{\mathrm{init}}\}$ ($1$ state).
- If $w$ ends in $0$, then $R \subseteq Q_0$ (at most $2^{n_0}$ states, including $\emptyset$).
- If $w$ ends in $1$, then $R \subseteq Q_1$ (at most $2^{n_1} - 1$ additional nonempty states).

This gives the **first bound**:
$$|Q(D)| \le 2^{n_1} + 2^{n_0} \le 2^{n_1 + 1}. \tag{1}$$
For the **second bound**, write any word $w$ ending in $1$ uniquely as $w = u \cdot 1^t$ with $t \ge 1$ and $u$ either $\varepsilon$ or ending in $0$. The subset $S_0 = \Delta(\{q_{\mathrm{init}}\}, u)$ belongs to $\{\{q_{\mathrm{init}}\}\} \cup 2^{Q_0}$. If $S_0 = \emptyset$, then $\Delta(S_0, 1^t) = \emptyset$ (already counted). For each of the at most $2^{n_0}$ nonempty choices of $S_0$, let $T_1 = \Delta(S_0, 1) \subseteq Q_1$; then $\Delta(S_0, 1^t)$ for $t = 1, 2, \dots$ is the subset trajectory $R_{t-1}$ of $T_1$ in the directed graph of $1$-transitions on $Q_1$ ($|Q_1| = n_1$). By Lemma 3, each choice of $S_0$ contributes at most $10 n_1^3 + (n_1 + 1) g(n_1)$ distinct subsets of $Q_1$. Adding $1 + 2^{n_0}$ for $\{q_{\mathrm{init}}\}$ and $2^{Q_0}$ gives:
$$|Q(D)| \le 1 + 2^{n_0} + 2^{n_0}\big(10 n_1^3 + (n_1 + 1) g(n_1)\big). \tag{2}$$

By Landau's theorem (1903), $\ln g(m) = (1 + o(1))\sqrt{m \ln m}$ as $m \to \infty$, so for large $n$ and $n_1 \ge n/2$:
$$\log_2\big(1 + 10 n_1^3 + (n_1 + 1) g(n_1)\big) = \big(\log_2 e + o(1)\big)\sqrt{n_1 \ln n_1}.$$
Set $x(n) := \frac{n}{2} + \frac{\log_2 e}{2\sqrt{2}}\sqrt{n \ln n}$.
- If $n_1 \le x(n)$, then (1) gives $|Q(D)| \le 2^{n_1 + 1} \le 2^{\frac{n}{2} + \left(\frac{\log_2 e}{2\sqrt{2}} + o(1)\right)\sqrt{n \ln n}}$.
- If $n_1 > x(n)$, then $n_0 = n - n_1 < \frac{n}{2} - \frac{\log_2 e}{2\sqrt{2}}\sqrt{n \ln n}$. Note that $f(t) = (n - t) + (1 + \varepsilon)(\log_2 e)\sqrt{t \ln t}$ is strictly decreasing on $[x(n), n]$ for all sufficiently large $n$ (its derivative is $-1 + O(\sqrt{(\ln n)/n}) < 0$). Hence (2) is maximized on $[x(n), n]$ at $t = x(n)$, where
$$\log_2 |Q(D)| \le n - x(n) + (\log_2 e + o(1))\sqrt{x(n)\ln x(n)} = \frac{n}{2} + \left(\frac{\log_2 e}{2\sqrt{2}} + o(1)\right)\sqrt{n \ln n},$$
using $\sqrt{x(n)\ln x(n)} = \frac{1}{\sqrt{2}}\sqrt{n \ln n}\,(1 + o(1))$ and $-\frac{1}{2\sqrt{2}} + \frac{1}{\sqrt{2}} = +\frac{1}{2\sqrt{2}}$.

Finally, if $L(E) \ne \{0, 1\}^*$, a shortest string $w \notin L(E)$ follows a simple path in $D$ from the initial state to a non-accepting state, visiting no state twice, so $|w| \le |Q(D)| - 1$. Thus $h(n) \le |Q(D)| - 1 \le 2^{\frac{n}{2} + \left(\frac{\log_2 e}{2\sqrt{2}} + o(1)\right)\sqrt{n \ln n}}$. $\square$

*Remark.* Theorem 1 recovers for $\Sigma = \{0, 1\}$ the exact RE-to-DFA upper bound of Martynova & Okhotin (`arXiv:2504.20555`, Theorem 1) by a completely self-contained proof.

---

## 5. Part II: Sharp Lower Bound Construction and Singleton-Complement Proof

### Lemma 4 (Revolving-Door Hamiltonian Cycle in $J(b, b/2)$)
*For every integer $n \ge 1$ and $0 \le r \le n$, define recursively the sequence $G(n, r)$ of binary strings of length $n$ and Hamming weight $r$ by:*
- $G(n, 0) = (0^n)$, $G(n, n) = (1^n)$,
- $G(n, r) = \big(G(n - 1, r) \cdot 0\big) \;\Vert\; \big(G(n - 1, r - 1)^R \cdot 1\big)$ *for $1 \le r \le n - 1$, where $L^R$ denotes sequence reversal.*

*Then for all $1 \le r \le n - 1$:*
1. *$G(n, r)$ is a permutation of $S_{n, r} := \{u \in \{0, 1\}^n : \mathrm{wt}(u) = r\}$, of length $\binom{n}{r}$.*
2. *The first and last elements of $G(n, r)$ are $\mathrm{first}(n, r) = 1^r 0^{n-r}$ and $\mathrm{last}(n, r) = 1^{r-1} 0^{n-r} 1$.*
3. *Every consecutive pair $(g_i, g_{i+1})$ in $G(n, r)$ differs by a single $(0, 1) \leftrightarrow (1, 0)$ swap.*
4. *Moreover, the wrap-around pair $(\mathrm{last}(n, r), \mathrm{first}(n, r))$ ALSO differs by a single $(0, 1) \leftrightarrow (1, 0)$ swap (at positions $r$ and $n$). In particular, for every even $b \ge 2$, $G(b, b/2) = (g_0, g_1, \dots, g_{M-1})$ ($M = \binom{b}{b/2}$) is a Hamiltonian cycle in the Johnson graph $J(b, b/2)$, so for every $u \in S_{b, b/2}$ its cyclic successor $\mathrm{next}(u)$ is obtained by flipping a unique $0$-bit $p(u) \in \{1, \dots, b\}$ to $1$ and a unique $1$-bit $q(u) \in \{1, \dots, b\}$ to $0$.*

*Proof.* By induction on $n$. For $n = 2, r = 1$: $G(2, 1) = (10, 01)$, satisfying (1)–(4). For $n \ge 3$ and $1 \le r \le n - 1$:
- (1) Immediate from $\binom{n}{r} = \binom{n-1}{r} + \binom{n-1}{r-1}$ and the disjointness of strings ending in $0$ and $1$.
- (2) $\mathrm{first}(n, r) = \mathrm{first}(n-1, r) \cdot 0 = 1^r 0^{n-1-r} 0 = 1^r 0^{n-r}$. For the last element, $\mathrm{last}(n, r) = \mathrm{first}(n-1, r-1) \cdot 1 = 1^{r-1} 0^{(n-1)-(r-1)} 1 = 1^{r-1} 0^{n-r} 1$.
- (3) Adjacent pairs within $G(n-1, r) \cdot 0$ and within $G(n-1, r-1)^R \cdot 1$ differ by a single swap by the induction hypothesis. At the seam between the two halves, the transition is from $\mathrm{last}(n-1, r) \cdot 0$ to $\mathrm{last}(n-1, r-1) \cdot 1$:
  - If $r = 1$: $0^{n-2} 1 0 \to 0^{n-1} 1$ (swaps positions $n-1$ and $n$).
  - If $r = n - 1$: $1^{n-1} 0 \to 1^{n-2} 0 1$ (swaps positions $n-1$ and $n$).
  - If $2 \le r \le n - 2$: $1^{r-1} 0^{n-1-r} 1 0 \to 1^{r-2} 0^{n-r} 1 1$ (swaps position $r - 1$, changing $1 \to 0$, and position $n$, changing $0 \to 1$).
- (4) Comparing $\mathrm{last}(n, r) = 1^{r-1} 0 0^{n-r-1} 1$ and $\mathrm{first}(n, r) = 1^{r-1} 1 0^{n-r-1} 0$, they differ solely at positions $r$ ($0 \to 1$) and $n$ ($1 \to 0$). $\square$

### Lemma 5 (One-Sided Monotone Swap Characterization)
*Let $u, v \in \{0, 1\}^b$ satisfy $\mathrm{wt}(u) = \mathrm{wt}(v) = b/2$.*
1. *(Carry-0 / Identity): If there is no index $r \in \{1, \dots, b\}$ with $u[r] = 0$ and $v[r] = 1$, then $v = u$.*
2. *(Carry-1 / Cyclic Successor): Let $(p(u), q(u))$ be the unique swap pair for $u \to \mathrm{next}(u)$ in $G(b, b/2)$, and define the forbidden set of size $b/2$:*
   $$F(u) := \{r \in \{1, \dots, b\} : (u[r] = 0 \text{ and } r \ne p(u)) \text{ or } r = q(u)\}.$$
   *If $v[r] = 0$ for every $r \in F(u)$, then $v = \mathrm{next}(u)$.*

*Proof.*
(1) The hypothesis says $v[r] \le u[r]$ for all $r$. Since $\sum_r v[r] = b/2 = \sum_r u[r]$, equality holds at every index, so $v = u$.
(2) By definition of $F(u)$, $v[r] = 0 = \mathrm{next}(u)[r]$ for every $r \in F(u)$. Since $|F(u)| = (b/2 - 1) + 1 = b/2$, the remaining set $\{1, \dots, b\} \setminus F(u)$ has size exactly $b/2$ and coincides with $\{r : \mathrm{next}(u)[r] = 1\}$. Because $\mathrm{wt}(v) = b/2$ and $v$ is $0$ on $F(u)$, $v$ must be $1$ at every index outside $F(u)$; hence $v = \mathrm{next}(u)$. $\square$

### 5.1 Explicit Construction of $E(b, s, \mathcal{P})$

Fix an even integer $b \ge 4$, an integer $s \ge 1$, and a finite set of distinct primes $\mathcal{P} = \{p_1, \dots, p_m\}$ satisfying
$$P := \prod_{i=1}^m p_i > s.$$ (Remark: $P \ge s$ already suffices in Step 3 below since $s_t \ge 1$; we keep $P > s$ for convenience.)
Set:
- $M := \binom{b}{b/2}$, $k := s b$, delimiter $\# := 0^{b+1}$ (length $d = b + 1$), and window length $L := k + b + 3 = s b + b + 3$.
- Let $G(b, b/2) = (g_0, g_1, \dots, g_{M-1})$ be the Hamiltonian cycle of Lemma 4, and write $S := \sum_{u \in S_{b, b/2}} u$ (a union of $M$ literals of length $b$), $S_{\ne 0} := \sum_{i=1}^{M-1} g_i$, $S_{\ne \mathrm{last}} := \sum_{i=0}^{M-2} g_i$, and $\bar{S}' := \sum_{u \in \{0,1\}^b \setminus (S_{b, b/2} \cup \{1 0^{b-1}\})} u$.
- Write $\Sigma = (0 + 1)$, $\Sigma^* = (0+1)^*$, $\Sigma^+ = (0+1)(0+1)^*$, and for any expression $X$, $X^{?}$ denotes $(X + \varepsilon)$.

Define the target **cyclic LSB-first base-$M$ counter word** $W_{b, s}$ of length $M^s L + (b + 1)$:
$$W_{b, s} := \# \, 1 \, B_0 \, 1 \, \# \, 1 \, B_1 \, 1 \, \# \, \cdots \, \# \, 1 \, B_{M^s - 1} \, 1 \, \#,$$
where for each $0 \le t < M^s$, writing $t = \sum_{j=0}^{s-1} d_j(t) M^j$ with $0 \le d_j(t) < M$, we set
$$B_t := g_{d_0(t)} \, g_{d_1(t)} \, \cdots \, g_{d_{s-1}(t)} \in (S_{b, b/2})^s.$$
Note that $B_0 = g_0^s$, $B_{M^s - 1} = g_{M-1}^s$, and for every $0 \le t < M^s - 1$, if $j^* \in \{0, \dots, s-1\}$ is the smallest index with $d_{j^*}(t) < M - 1$, then $B_{t+1}$ is obtained from $B_t$ by replacing $g_{d_j(t)} \mapsto \mathrm{next}(g_{d_j(t)})$ for all $0 \le j \le j^*$ (carry-in $= 1$) and leaving $g_{d_j(t)}$ unchanged for all $j > j^*$ (carry-in $= 0$).

Now define the binary regular expression
$$E(b, s, \mathcal{P}) := E_{\text{struct}} + E_{\text{len}} + E_{\text{start}} + E_{\text{end}} + E_{\text{step}}$$
as the union of the following five components:

1. **$E_{\text{struct}} = E_{1a} + E_{1b} + E_{1c} + E_{1d} + E_{1e}$ (Global syntax):**
   - $E_{1a}$ (does not start with $\pi = \# 1 = 0^{b+1} 1$):
     $$E_{1a} := \sum_{j=0}^{b+1} \pi[1..j] \;+\; \sum_{j=0}^{b+1} \pi[1..j] \, \overline{\pi[j+1]} \, \Sigma^*.$$
   - $E_{1b}$ (does not end with $\sigma = 1 \# = 1 0^{b+1}$):
     $$E_{1b} := \sum_{j=0}^{b+1} \sigma[b+3-j..b+2] \;+\; \sum_{j=0}^{b+1} \Sigma^* \, \overline{\sigma[b+2-j]} \, \sigma[b+3-j..b+2].$$
   - $E_{1c}$ (contains $0^{b+2}$, preventing overlapping or un-flanked delimiters):
     $$E_{1c} := \Sigma^* \, 0^{b+2} \, \Sigma^*.$$
   - $E_{1d}$ (empty block $\# 1 1 \#$):
     $$E_{1d} := \Sigma^* \, \# \, 11 \, \# \, \Sigma^*.$$
   - $E_{1e}$ (block not in $S^+$):
     $$E_{1e} := \Sigma^* \, \# \, 1 \, S^* \, \Big( \bar{S}' \Sigma^* + 1 0^{b-1}(1 + 01)\Sigma^* + 1 0^{b-1} 0^? + (\Sigma^?)^{b-1} \Big).$$

2. **$E_{\text{len}} = \sum_{p \in \mathcal{P}} E_{\text{len}, p}$ (CRT prime-moduli check forcing $|C_t|/b \equiv s \pmod{p}$):**
   For each $p \in \mathcal{P}$, let $r = s \bmod p \in \{0, \dots, p-1\}$ and define the remainder union $R_{p, r}$ matching $S^j$ for all $j \in \{0, \dots, p-1\} \setminus \{r\}$:
   $$R_{p, r} := \begin{cases} S (S^?)^{p-2}, & r = 0, \\ (S^?)^{p-2}, & r = p - 1, \\ (S^?)^{r-1} + S^{r+1}(S^?)^{p-2-r}, & 1 \le r \le p - 2, \end{cases}$$
   and set
   $$E_{\text{len}, p} := \Sigma^* \, \# \, 1 \, (S^p)^* \, R_{p, r} \, 1 \, \# \, \Sigma^*.$$

3. **$E_{\text{start}}$ and $E_{\text{end}} = E_{\text{end}1} + E_{\text{end}2}$ (Boundary blocks):**
   $$E_{\text{start}} := \# \, 1 \, g_0^* \, S_{\ne 0} \, \Sigma^*,$$
   $$E_{\text{end}1} := \Sigma^* \, \# \, 1 \, S^* \, S_{\ne \mathrm{last}} \, g_{M-1}^* \, 1 \, \#, \qquad E_{\text{end}2} := \Sigma^* \, \# \, 1 \, g_{M-1} g_{M-1}^* \, 1 \, \# \, \Sigma^+.$$

4. **$E_{\text{step}}$ (Single factored transition and delimiter-propagation checker):**
   $$E_{\text{step}} := \Sigma^* \, \big( A_{\text{delim}} + A_{\text{carry0}} + A_{\text{carry1}} \big) \, \Sigma^{L - 1 - b} \, 1 \, \Sigma^*,$$
   where:
   - **Branch A (Delimiter propagation):** $A_{\text{delim}} := \# \, (\Sigma^?)^b$.
   - **Branch B (Carry-0 preservation):** $A_{\text{carry0}} := \# \, 1 \, g_{M-1}^* \, S_{\ne \mathrm{last}} \, S^* \, (\Sigma^?)^{b-1} \, 0 \, \Sigma^b$.
   - **Branch C (Carry-1 single swap):**
     $$A_{\text{carry1}} := \# \, 1 \, g_{M-1}^* \, \left( \sum_{u \in S_{b, b/2}} u \left( \sum_{r \in F(u)} \Sigma^r \right) \right).$$

Notice that $L - 1 - b = (sb + b + 3) - 1 - b = k + 2 \ge 6$ for all $b \ge 4, s \ge 1$, so $\Sigma^{L - 1 - b}$ is well-defined and appears **exactly once** in the entire expression $E(b, s, \mathcal{P})$.

---

### Theorem 2 (Exact Singleton-Complement Theorem)
*For every even $b \ge 4$, every $s \ge 1$, and every finite set of distinct primes $\mathcal{P}$ with $\prod_{p \in \mathcal{P}} p > s$,*
$$\{0, 1\}^* \setminus L\big(E(b, s, \mathcal{P})\big) \;=\; \{W_{b, s}\}.$$
*In particular, $\mathrm{lssns}\big(E(b, s, \mathcal{P})\big) = |W_{b, s}| = \binom{b}{b/2}^s (s b + b + 3) + (b + 1)$.*

*Proof.* We prove both directions: (I) $W_{b, s} \notin L(E)$, and (II) every $x \in \{0, 1\}^* \setminus L(E)$ equals $W_{b, s}$.

#### Direction (I): $W_{b, s} \notin L(E)$.
First observe a key separation property: every $u \in S_{b, b/2}$ contains exactly $b/2$ zeros and $b/2$ ones, so any concatenation of elements of $S_{b, b/2}$ contains at most $b$ consecutive zeros. Because every block $B_t \in (S_{b, b/2})^s$ is flanked by `1`s (`1 B_t 1`), no substring of `1 B_t 1` equals $\# = 0^{b+1}$, and no `#` in $W_{b,s}$ is adjacent to another `0`. Therefore:
- The occurrences of $\# = 0^{b+1}$ in $W_{b, s}$ are **precisely** the $M^s + 1$ disjoint substrings at starting indices $0, L, 2L, \dots, M^s L$.
- Clearly $W_{b, s} \notin L(E_{1a} + E_{1b} + E_{1c} + E_{1d})$.
- For $E_{1e}$: any match of $\# 1 S^*$ in $W_{b, s}$ must start at some delimiter $t L$ and consume $m \in \{0, \dots, s\}$ complete sub-blocks of $B_t$ (since $S^*$ cannot contain $\#$, it cannot cross the trailing `1 #`, and the flanking `1` followed by $0^{b-1}$ has weight $1 \ne b/2$ for $b \ge 4$, so no element of $S$ can start at the flanking `1`). Thus the suffix of $W_{b, s}$ immediately following $\# 1 S^*$ either starts with another sub-block $u \in S_{b, b/2}$ (length $\ge b$, not in $\bar{S}'$, not $10^{b-1}$) or starts with $1 \# = (1 0^{b-1}) 00$ (length $\ge b + 2$, followed by $00$, hence disjoint from $\bar{S}' \Sigma^*$, $1 0^{b-1}(1+01)\Sigma^*$, $10^{b-1} 0^?$, and $(\Sigma^?)^{b-1}$). Hence $W_{b, s} \notin L(E_{1e})$.
- For $E_{\text{len}}$: any match of $\# 1 S^* 1 \#$ in $W_{b, s}$ must span a single complete block $\# 1 B_t 1 \#$ (as $S^*$ cannot contain $\#$), which has exactly $s$ sub-blocks from $S$. Since $s \equiv r \pmod{p}$, $R_{p, r}$ cannot match. Thus $W_{b, s} \notin L(E_{\text{len}})$.
- For $E_{\text{start}}$ and $E_{\text{end}}$: $B_0 = g_0^s$, $B_{M^s - 1} = g_{M-1}^s$, and $B_t \ne g_{M-1}^s$ for all $t < M^s - 1$. Because $g_0^*$ and $S^*$ cannot cross $\#$, $W_{b, s} \notin L(E_{\text{start}} + E_{\text{end}})$.
- For $E_{\text{step}}$: index characters of $W_{b, s}$ starting at $0$.
  - *Branch A:* `#` matches $[t L, t L + b]$. After $(\Sigma^?)^b$ (length $m \in \{0, \dots, b\}$) and $\Sigma^{L - 1 - b}$, the final `1` must match index $(t L + b) + 1 + m + (L - 1 - b) = (t + 1) L + m$. If $t = M^s$, this index exceeds $|W_{b, s}| - 1$. If $0 \le t < M^s$, then $[(t+1)L, (t+1)L + b]$ is the $(t+1)$-st delimiter $\# = 0^{b+1}$, which is all `0`s. So Branch A never matches $W_{b, s}$.
  - *Branch B:* $\# 1 g_{M-1}^* S_{\ne \mathrm{last}} S^*$ starts at some $t L$ ($t < M^s - 1$, since $B_{M^s - 1} = g_{M-1}^s$ has no $S_{\ne \mathrm{last}}$) and stops at some sub-block boundary inside $B_t$ strictly after the first sub-block $v_{j^*} \ne g_{M-1}$ (or at the end of $B_t$). Then $(\Sigma^?)^{b-1} 0$ ends at an index $i$ with $W_{b,s}[i] = 0$, which is either: (i) a `0`-bit inside some sub-block $v_j$ of $B_t$ with $j > j^*$ (carry-in $= 0$), where $B_{t+1} = \mathrm{next}(B_t)$ agrees with $B_t$, so $W_{b,s}[i + L] = 0$; or (ii) if $S^*$ consumed all of $B_t$, then $(\Sigma^?)^{b-1} 0$ reads the flanking `1` plus $0 \le c \le b-2$ zeros of the next `#`, landing at a `0` inside the $(t+1)$-st delimiter `#`, where $W_{b,s}[i + L]$ lies inside the $(t+2)$-nd delimiter `#` (or past end of string) and is never `1`. After $\Sigma^b \Sigma^{L-1-b} = \Sigma^{L-1}$, the trailing `1` checks index $i + L$, so Branch B never matches $W_{b, s}$.
  - *Branch C:* $\# 1 g_{M-1}^* u$ starts at some $t L$ and matches a sub-block $u = v_j$ of $B_t$ occupying $[a, a + b - 1]$ with $v_0 = \cdots = v_{j-1} = g_{M-1}$ (carry-in $= 1$; note $u \in S$ cannot start at the flanking `1` because $1 0^{b-1} \notin S$ for $b \ge 4$). After $\Sigma^r$ ($r \in F(u)$) and $\Sigma^{L-1-b}$, the trailing `1` checks index $(a + b - 1) + 1 + r + (L - 1 - b) = (a + r - 1) + L$. If $t = M^s - 1$, then $a + r - 1 + L \ge M^s L + (b + 1) = |W_{b, s}|$, past the end of $W_{b, s}$ (since $a \ge (M^s - 1)L + b + 2$ and $r \ge 1$). If $t < M^s - 1$, then $W_{b, s}[a + r - 1 + L] = \mathrm{next}(u)[r] = 0$ by definition of $F(u)$. So Branch C never matches $W_{b, s}$.

Hence $W_{b, s} \notin L(E)$.

#### Direction (II): Every $x \in \{0, 1\}^* \setminus L(E)$ equals $W_{b, s}$.
Let $x \in \{0, 1\}^* \setminus L(E)$.

**Step 1 (Block decomposition).** Since $x \notin L(E_{1a} + E_{1b} + E_{1c})$, $x$ starts with $\# 1$, ends with $1 \#$, and contains no $0^{b+2}$. Thus every occurrence of $\# = 0^{b+1}$ in $x$ is disjoint from all others and (except at the start/end of $x$) is immediately preceded and followed by `1`. Wait: if $x = \# 1 \#$ (only one `1` between the two `#`s), then after `# 1` ($S^*$ takes 0 iterations) the remainder is $0^{b+1}$, whose length-$b$ prefix $0^b \in \bar{S}'$, so $x \in L(E_{1e})$, contradiction. Hence every pair of consecutive `#`s is separated by $1 C_t 1$ for some string $C_t \in \{0, 1\}^*$ containing no `#`. Since $x \notin L(E_{1d})$, each $C_t$ is nonempty. Thus $x$ decomposes uniquely as
$$x = \# \, 1 \, C_0 \, 1 \, \# \, 1 \, C_1 \, 1 \, \# \, \cdots \, \# \, 1 \, C_{N-1} \, 1 \, \# \qquad (N \ge 1),$$
with each $C_t \ne \varepsilon$ containing no $\#$.

**Step 2 (Every $C_t \in S_{b, b/2}^+$).** Fix $t \in \{0, \dots, N-1\}$ and factor $C_t = v_1 \cdots v_m y$ greedily with $v_i \in S_{b, b/2}$ maximal ($m \ge 0$), so $y$ has no prefix in $S_{b, b/2}$. Suppose for contradiction that $y \ne \varepsilon$. Consider the suffix $y \, 1 \, \# \, \cdots$ of $x$ starting right after $\# 1 v_1 \cdots v_m \in \# 1 S^*$. Its length is at least $|1 \#| = b + 2 > b$. Let $z \in \{0, 1\}^b$ be its length-$b$ prefix.
- *Case 2a ($|y| \ge b$):* Then $z$ is a prefix of $y$, so $z \notin S_{b, b/2}$. If $z \ne 1 0^{b-1}$, then $z \in \bar{S}'$ and $x \in L(E_{1e})$, contradiction. If $z = 1 0^{b-1}$, what follows $z$ in $y \, 1 \, \# \, \cdots$? It cannot be $00$, because $1 0^{b-1} \cdot 00 = 1 0^{b+1}$ would put $0^{b+1} = \#$ either inside $C_t$ (impossible) or starting at the `0`s of $z$ overlapping the trailing `1 #` (impossible since the trailing `1` sits between $y$ and `#`, so $0^{b-1}$ in $y$ is immediately followed by `1`, not `00`). Hence $z = 1 0^{b-1}$ is followed by `1`, `01`, or ends within $1$ symbol, so $x \in L(E_{1e})$, contradiction.
- *Case 2b ($1 \le |y| = a \le b - 1$):* Then $z = y \cdot 1 \cdot 0^{b - a - 1}$. If $z \notin S_{b, b/2}$, then $z$ cannot be $1 0^{b-1}$ (which has only one `1`, whereas $y \cdot 1$ has its `1` at position $a + 1 \ge 2$), so $z \in \bar{S}'$ and $x \in L(E_{1e})$, contradiction. If $z \in S_{b, b/2}$, then $\mathrm{wt}(z) = \mathrm{wt}(y) + 1 = b/2$, whence $a = |y| \ge \mathrm{wt}(y) = b/2 - 1$. The substring of $x$ immediately following $\# 1 v_1 \cdots v_m z \in \# 1 S^*$ therefore begins with the remaining $(b + 1) - (b - a - 1) = a + 2 \ge b/2 + 1$ zeros of $\# = 0^{b+1}$. If fewer than $b$ characters remain in $x$, then $(\Sigma^?)^{b-1}$ in $E_{1e}$ accepts $x$; otherwise the next $b$-bit block $z'$ begins with $0^{b/2 + 1}$, so $\mathrm{wt}(z') \le b/2 - 1 < b/2$ and $z' \ne 1 0^{b-1}$, whence $z' \in \bar{S}'$ and $E_{1e}$ accepts $x$, contradiction.

Therefore $y = \varepsilon$, so $C_t \in (S_{b, b/2})^+$ for every $t$. Let $s_t := |C_t| / b \ge 1$.

**Step 3 (CRT lower bound $s_t \ge s$).** For every $t$ and every $p \in \mathcal{P}$, since $x \notin L(E_{\text{len}, p})$ and $C_t \in S^{s_t}$, we must have $s_t \equiv s \pmod{p}$. By the Chinese Remainder Theorem, $s_t \equiv s \pmod{P}$. Since $s_t \ge 1$ and $1 \le s < P$, it follows that $s_t \ge s$ for all $t \in \{0, \dots, N-1\}$.

**Step 4 (Exact length $s_t = s$ for every $t$ by induction).** Let $p_t$ denote the starting index of the $t$-th delimiter `#` in $x$ ($0 \le t \le N$, with $p_0 = 0$). We prove by induction on $t$ that $p_t = t L$ for all $0 \le t \le N$ (equivalently $s_t = s$ for all $0 \le t < N$). The base case $t = 0$ is $p_0 = 0$. Suppose $p_t = t L$ for some $0 \le t < N$. Because $s_t \ge s$, we have
$$p_{t+1} = p_t + (b + 1) + 2 + s_t b \ge t L + L = (t + 1) L.$$
In particular, $|x| \ge p_{t+1} + (b + 1) \ge (t + 1) L + (b + 1)$, so indices $(t+1)L, \dots, (t+1)L + b$ all exist in $x$. Since $x \notin L(E_{\text{step}})$, Branch A applied to the $t$-th delimiter `#` at $[tL, tL+b]$ forces $x[(t+1)L + m] = 0$ for every $m \in \{0, \dots, b\}$. Thus $x[(t+1)L .. (t+1)L + b] = 0^{b+1} = \#$ is an occurrence of `#`. Because no `#` can occur inside $1 C_t 1$, this occurrence cannot lie strictly before $p_{t+1}$; hence $p_{t+1} \le (t+1)L$. Combined with $p_{t+1} \ge (t+1)L$, we get $p_{t+1} = (t+1)L$ and $s_t = s$.

**Step 5 (Exact counter progression $C_t = B_t$ and $N = M^s$).**
- Since $x \notin L(E_{\text{start}})$ and $s_0 = s$, $C_0$ contains no sub-block in $S_{\ne 0}$, so $C_0 = g_0^s = B_0$.
- Since $x \notin L(E_{\text{end}1} + E_{\text{end}2})$ and $s_t = s$, we have $C_{N-1} = g_{M-1}^s = B_{M^s - 1}$, while $C_t \ne g_{M-1}^s$ for every $0 \le t < N - 1$.
- For any $0 \le t < N - 1$, write $C_t = u_0 u_1 \cdots u_{s-1}$ and $C_{t+1} = v_0 v_1 \cdots v_{s-1}$ with $u_j, v_j \in S_{b, b/2}$. Since $C_t \ne g_{M-1}^s$, there is a smallest index $j^* \in \{0, \dots, s-1\}$ with $u_{j^*} \ne g_{M-1}$.
  - For every $0 \le j \le j^*$, we have $u_0 = \cdots = u_{j-1} = g_{M-1}$, so Branch C of $E_{\text{step}}$ applies to sub-block $u_j$ and forces $v_j[r] = 0$ for every $r \in F(u_j)$. By Lemma 5(2), $v_j = \mathrm{next}(u_j)$.
  - For every $j^* < j \le s - 1$, the prefix before $u_j$ matches $\# 1 g_{M-1}^* S_{\ne \mathrm{last}} S^*$, so Branch B of $E_{\text{step}}$ applies to every $0$-bit of $u_j$ and forces $v_j[r] = 0$ whenever $u_j[r] = 0$. By Lemma 5(1), $v_j = u_j$.
  Hence $C_{t+1}$ is the exact base-$M$ successor of $C_t$.

By induction on $t$, $C_t = B_t$ for all $0 \le t < N$. Since $B_{M^s - 1}$ is the first and unique block equal to $g_{M-1}^s$, we must have $N = M^s$ and $x = W_{b, s}$. $\square$

---

### Lemma 6 (Exact Width Accounting and Monotonicity Padding)
*For every even $b \ge 4$, $s \ge 1$, and prime set $\mathcal{P}$ with $\prod_{p \in \mathcal{P}} p > s$, letting $M = \binom{b}{b/2}$ and $k = sb$:*
1. *The alphabetic width of $E(b, s, \mathcal{P})$ satisfies*
   $$|\mathrm{alph}(E(b, s, \mathcal{P}))| \;\le\; 2k + b \cdot 2^b + M\!\left(\frac{3}{4} b^2 + \frac{13}{2} b + 3 b \sum_{p \in \mathcal{P}} p\right) + 2b^2 + 36b + 73 + (2b + 8)|\mathcal{P}|.$$
2. *For every integer $n \ge |\mathrm{alph}(E(b, s, \mathcal{P}))|$, the padded expression $E' := E(b, s, \mathcal{P}) + \underbrace{0 + \cdots + 0}_{n - |\mathrm{alph}(E)|}$ satisfies $|\mathrm{alph}(E')| = n$ and $\{0, 1\}^* \setminus L(E') = \{W_{b, s}\}$.*

*Proof.*
(1) Counting symbol occurrences component by component (using $|\mathrm{alph}(\Sigma)| = |\mathrm{alph}(\Sigma^*)| = 2$, $|\mathrm{alph}(\Sigma^+)| = 4$, $|\mathrm{alph}(S)| = bM$, $|\mathrm{alph}(\#)| = b + 1$):
- $|\mathrm{alph}(E_{1a})| = |\mathrm{alph}(E_{1b})| = \sum_{j=0}^{b+1} j + \sum_{j=0}^{b+1} (j + 3) = (b + 2)(b + 4) = b^2 + 6b + 8$.
- $|\mathrm{alph}(E_{1c})| = b + 6$; $|\mathrm{alph}(E_{1d})| = 2b + 8$.
- $|\mathrm{alph}(E_{1e})| = (2 + b + 1 + 1 + bM) + (b(2^b - M - 1) + 2) + (b + 5) + (b + 1) + 2(b - 1) = b \cdot 2^b + 4b + 10$.
- For each $p \in \mathcal{P}$, $|\mathrm{alph}(R_{p, r})| \le (2p - 1) b M$, so $|\mathrm{alph}(E_{\text{len}, p})| \le 3p b M + 2b + 8$.
- $|\mathrm{alph}(E_{\text{start}})| = b M + b + 4$; $|\mathrm{alph}(E_{\text{end}})| = (2bM + 2b + 6) + (4b + 10) = 2bM + 6b + 16$.
- In $E_{\text{step}}$: the shared frame $\Sigma^* (\dots) \Sigma^{L-1-b} 1 \Sigma^*$ has width $2 + 2(k + 2) + 1 + 2 = 2k + 9$. Inside the union: $|\mathrm{alph}(A_{\text{delim}})| = 3b + 1$; $|\mathrm{alph}(A_{\text{carry0}})| = 2bM + 5b + 1$; in $A_{\text{carry1}}$, prefix $\# 1 g_{M-1}^*$ has width $2b + 2$, and for each $u \in S_{b, b/2}$ the set $F(u)$ has size $b/2$ inside $\{1, \dots, b\}$, so $\sum_{r \in F(u)} 2r \le \sum_{j = b/2 + 1}^{b} 2j = \frac{3}{4} b^2 + \frac{1}{2} b$, giving width at most $M(\frac{3}{4}b^2 + \frac{3}{2}b) + 2b + 2$. Thus $|\mathrm{alph}(E_{\text{step}})| \le 2k + M(\frac{3}{4}b^2 + \frac{7}{2}b) + 10b + 13$.

Summing all terms yields the stated bound (checked explicitly in `verify.py`).

(2) Because $0$ is a proper prefix of $\# 1 = 0^{b+1} 1$ (since $b \ge 4$), we have $0 \in L(E_{1a}) \subseteq L(E)$. Hence adding $n - |\mathrm{alph}(E)|$ copies of `+ 0` leaves $L(E)$ unchanged while bringing $|\mathrm{alph}(E')|$ to exactly $n$. $\square$

### Lemma 7 (Elementary Central Binomial and Chebyshev Bounds)
1. *For every integer $m \ge 1$, $\binom{2m}{m} \ge \frac{4^m}{2\sqrt{m}}$.*
2. *For every integer $x \ge 11$, Chebyshev's first function satisfies $\vartheta(x) := \sum_{p \le x} \ln p > \frac{1}{2} x$.*

*Proof.*
(1) By induction on $m$: for $m = 1$, $\binom{2}{1} = 2 = \frac{4^1}{2\sqrt{1}}$. For the inductive step, squaring the ratio gives
$$\left(\frac{\binom{2m+2}{m+1}/4^{m+1}}{\binom{2m}{m}/4^m}\right)^2 = \left(\frac{2m + 1}{2m + 2}\right)^2 = \frac{4m^2 + 4m + 1}{4(m+1)^2} > \frac{4m^2 + 4m}{4(m+1)^2} = \frac{m}{m + 1},$$
so $\binom{2m+2}{m+1}/4^{m+1} > \frac{1}{2\sqrt{m}}\sqrt{\frac{m}{m+1}} = \frac{1}{2\sqrt{m+1}}$.
(2) By Rosser and Schoenfeld (1962, Theorem 10), $\vartheta(x) > 0.84 x > \frac{1}{2} x$ for all $x \ge 101$; for $11 \le x \le 100$, direct exact evaluation confirms $\vartheta(x) > \frac{1}{2} x$ (verified up to $x = 2000$ in `verify.py`). $\square$

### Theorem 3 (Proof of the Main Theorem Lower Bound)
*For all sufficiently large $n \in \mathbb{N}$,*
$$h_1(n) \;\ge\; 2^{\frac{n}{2} - \left(\frac{1}{4} + o(1)\right)\frac{n \log_2 \log_2 n}{\log_2 n}}.$$

*Proof.* Given $n$ sufficiently large (so that $b \ge 4$ below), set
$$b := 2\left\lfloor \frac{1}{2}\log_2 n - 2 \log_2 \log_2 n \right\rfloor.$$
Then $b$ is even, $b = \log_2 n - 4 \log_2 \log_2 n - O(1)$, and $2^b \le \frac{n}{(\log_2 n)^4}$.

Let $x := \max\big(11, \lceil 2 \ln(n + 1) \rceil\big)$ and let $\mathcal{P} = \{p \text{ prime} : p \le x\}$. By Lemma 7(2), $\prod_{p \in \mathcal{P}} p = e^{\vartheta(x)} > e^{x/2} \ge n + 1 > s$ for every $s \le n$. Moreover, $|\mathcal{P}| \le x = O(\ln n)$ and $\sum_{p \in \mathcal{P}} p \le x^2 = O((\ln n)^2)$.

Define the $s$-independent upper-bound overhead from Lemma 6(1):
$$\Omega(b, \mathcal{P}) := b \cdot 2^b + M\!\left(\frac{3}{4} b^2 + \frac{13}{2} b + 3 b \sum_{p \in \mathcal{P}} p\right) + 2b^2 + 36b + 73 + (2b + 8)|\mathcal{P}|.$$
By Lemma 6(1), $|\mathrm{alph}(E(b, s, \mathcal{P}))| \le 2 s b + \Omega(b, \mathcal{P})$ for every $s \ge 1$, and
$$\Omega(b, \mathcal{P}) \le 2^b \cdot O\!\left(b (\ln n)^2\right) \le \frac{n}{(\log_2 n)^4} \cdot O\!\left((\log_2 n)^3\right) = O\!\left(\frac{n}{\log_2 n}\right).$$
Choose $s := \left\lfloor \frac{n - \Omega(b, \mathcal{P})}{2b} \right\rfloor$. For all sufficiently large $n$, we have $1 \le s < n$ and $|\mathrm{alph}(E(b, s, \mathcal{P}))| \le 2sb + \Omega(b, \mathcal{P}) \le n$. By Lemma 6(2), padding $E(b, s, \mathcal{P})$ with $n - |\mathrm{alph}(E)|$ copies of `+ 0` gives a regular expression $E_n$ with $|\mathrm{alph}(E_n)| = n$ and $\{0, 1\}^* \setminus L(E_n) = \{W_{b, s}\}$.

Since $k := sb = \frac{n - \Omega(b, \mathcal{P})}{2} - O(b) = \frac{n}{2} - O\!\left(\frac{n}{\log_2 n}\right)$, Theorem 2 and Lemma 7(1) (with $m = b/2$, so $2\sqrt{m} = \sqrt{2b}$) give
$$h_1(n) \;\ge\; |W_{b, s}| \;>\; \binom{b}{b/2}^s \;\ge\; \left(\frac{2^b}{\sqrt{2b}}\right)^{k/b} = 2^{k - \frac{k}{2b}\log_2(2b)}.$$
Finally,
$$\frac{k}{2b}\log_2(2b) = \frac{\frac{n}{2} - O(n / \log_2 n)}{2\big(\log_2 n - O(\log_2 \log_2 n)\big)} \big(\log_2 \log_2 n + 1 + o(1)\big) = \left(\frac{1}{4} + o(1)\right)\frac{n \log_2 \log_2 n}{\log_2 n}.$$
Therefore
$$\log_2 h_1(n) \;\ge\; \frac{n}{2} - \left(\frac{1}{4} + o(1)\right)\frac{n \log_2 \log_2 n}{\log_2 n}.$$
Combining this with Theorem 1 completes the proof of the Main Theorem:
$$\lim_{n \to \infty} \frac{\log_2 h_1(n)}{n} = \lim_{n \to \infty} \frac{\log_2 h(n)}{n} = \frac{1}{2}. \qquad \square$$

---

## 6. Computational Verification Summary

The standalone stdlib-only verifier `verify.py` (zero `assert` statements; passes `python -O -W error` printing `ALL CHECKS PASSED`) independently verifies:

1. **Revolving-Door Hamiltonian Cycles (`J(b, b/2)`):** Exhaustively verifies Lemma 4 for all even $b \in \{2, 4, 6, 8, 10, 12\}$ (all $\binom{b}{b/2}$ distinct elements, exact endpoints, and single $(0,1)\leftrightarrow(1,0)$ swap at every cyclic step including wrap-around).
2. **Exhaustive Exact Complement Verification over all of $\{0, 1\}^*$:** Compiles $E(b, s, \mathcal{P})$ into exact Glushkov NFAs (verifying the last-symbol-remembering invariant $Q = \{q_{\mathrm{init}}\} \sqcup Q_0 \sqcup Q_1$ and exact alphabetic width formulas), computes the exact minimal DFA of the complement of $E_{\text{struct}} + E_{\text{len}} + E_{\text{start}} + E_{\text{end}}$, and runs pruned exact product search against the Glushkov NFA of $E_{\text{step}}$ (verifying right-extension closure of acceptance). This exhaustively proves $\{0, 1\}^* \setminus L(E) = \{W_{b, s}\}$ over **all infinitely many strings in $\{0, 1\}^*$** for:
   - $(b, s, \mathcal{P}) = (4, 1, \{2\})$: $|\mathrm{alph}(E)| = 589 \le 709$, $|W| = 71$ ($89$ live product states).
   - $(b, s, \mathcal{P}) = (4, 2, \{3\})$: $|\mathrm{alph}(E)| = 645 \le 789$, $|W| = 545$ ($740$ live product states; already exceeds $2^{645/75} \approx 388$).
   - $(b, s, \mathcal{P}) = (4, 3, \{2, 3\})$: $|\mathrm{alph}(E)| = 741 \le 957$, $|W| = 4109$ ($5716$ live product states).
   - $(b, s, \mathcal{P}) = (6, 1, \{2\})$: $|\mathrm{alph}(E)| = 2157 \le 2817$, $|W| = 307$ ($432$ live product states).
   - Also verifies exact `+ 0` padding invariance.
3. **Analytical Lemmas:** Exact integer verification of Lemma 7(1) ($4m\binom{2m}{m}^2 \ge 16^m$) for $1 \le m \le 200$, Chebyshev's $\vartheta(x) > x/2$ for $11 \le x \le 2000$, and Lemma 3's $10 m^3 + (m+1) g(m)$ unary-NFA subset bound on Wielandt extremal matrices, coprime-cycle graphs, and $200$ random NFAs.
4. **Asymptotic Exponent Progression:** Confirms monotonic climb of $\log_2(|W|)/n_{\mathrm{ub}}$ past $0.4726$ (over $35\times$ the classical $1/75 \approx 0.01333$ exponent) approaching the exact limit $1/2$.

---

## 7. Scope and Remaining Open Refinements
- **What is completely, unconditionally resolved:** Open Problem 6 of Ellul–Krawetz–Shallit–Wang (2005) asks for a closed form or better upper and lower bounds for $h(n) = \max_{|\mathrm{alph}(E)| = n} \mathrm{lssns}(E)$ over $\{0, 1\}$, improving $2^{n/75} < h(n) \le 2^n$. We completely resolve the **exact exponential growth rate**, proving $\lim_{n \to \infty} \frac{\log_2 h(n)}{n} = \frac{1}{2}$ (and the same for the singleton-complement function $h_1(n)$ and any fixed alphabet $|\Sigma| \ge 2$).
- **What remains open:**
  1. **No exact closed form** is obtained for finite $n$ (nor is a simple closed form expected given the Landau-function dependence in the upper bound).
  2. **Sub-exponential second-order gap:** Our bounds place $\log_2 h(n)$ in the interval
     $$\left[\frac{n}{2} - \left(\frac{1}{4} + o(1)\right)\frac{n \log_2 \log_2 n}{\log_2 n},\;\; \frac{n}{2} + \left(\frac{\log_2 e}{2\sqrt{2}} + o(1)\right)\sqrt{n \ln n}\right].$$
     A compelling open refinement is whether $h(n)$ can ever exceed $2^{n/2}$ (i.e., whether the second-order term is positive of order $+\sqrt{n}(\log n)^{\Theta(1)}$, as Martynova & Okhotin showed for DFA state complexity) or remains $\le 2^{n/2 + o(\sqrt{n/\log n})}$.

---

## 8. References

1. K. Ellul, B. Krawetz, J. Shallit, and M.-w. Wang, *Regular expressions: new results and open problems*, J. Autom. Lang. Comb. **10** (2005), no. 4, 407–437.
2. O. Martynova and A. Okhotin, *From regular expressions to deterministic finite automata: $2^{\frac{n}{2} + \sqrt{n}(\log n)^{\Theta(1)}}$ states are necessary and sufficient*, `arXiv:2504.20555v1`, April 2025.
3. V. M. Glushkov, *The abstract theory of automata*, Russian Math. Surveys **16** (1961), no. 5, 1–53.
4. M. Chrobak, *Finite automata and unary languages*, Theoret. Comput. Sci. **47** (1986), 149–158; Errata, **302** (2003), 497–498.
5. E. Landau, *Über die Maximalordnung der Permutationen gegebenen Grades*, Arch. Math. Phys. **5** (1903), 92–103.
6. J. B. Rosser and L. Schoenfeld, *Approximate formulas for some functions of prime numbers*, Illinois J. Math. **6** (1962), 64–94.
7. A. Nijenhuis and H. S. Wilf, *Combinatorial Algorithms*, Academic Press, 1975 (revolving-door combinations).

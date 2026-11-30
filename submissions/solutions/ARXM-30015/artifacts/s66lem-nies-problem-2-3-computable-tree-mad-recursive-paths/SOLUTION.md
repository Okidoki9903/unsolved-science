# [ARXM-30015] Solution: Unconditional Affirmative Resolution of Andre Nies's Problem 2.3 (Computable Tree with Infinite MAD Recursive Paths)

## 1. Target Identification & Verbatim Statement

- **Catalog ID:** `ARXM-30015` (*Open Problems in Mathematical Logic*, `unsolvedscience.org`)
- **Primary Source:** G. Barmpalias, S. Gao, J. He, T. Kihara, A. Nies, T. Slaman, C.-M. Tran, D. Turetsky, P. Welch, L. Yu, H. Zhang, *Open Problems in Mathematical Logic* (Problem Sessions of the Tianyuan Workshop on Definability and Computation, June 22–26, 2026), arXiv:2608.26628v2 (`ProblemList20260901.tex`, downloaded to `<primary-source-archive>`).
- **Specific Subproblem:** Section 2 (Andre Nies — Computability Theory), **Problem 2.3** (lines 384–389 of `ProblemList20260901.tex`).

### Verbatim LaTeX Statement
```latex
Let Rec denote the class of recursive sets. 


\begin{problem}
    Is there a $\Pi^0_1$ class $C$ such that $|C\cap {\rm Rec}|=\infty$ and $C\cap {\rm Rec}$ is maximally almost disjoint among the recursive sets?
\end{problem}
```

### Standard Conventions & Quantifiers
We identify subsets $X \subseteq \omega$ with their characteristic functions in Cantor space $2^\omega$, where $\mathrm{Rec} \subseteq 2^\omega$ denotes the class of computable (recursive) subsets of $\omega$.
- A **$\Pi^0_1$ class** is a set $C = [T] \subseteq 2^\omega$ of infinite paths through a computable binary tree $T \subseteq 2^{<\omega}$.
- A family $\mathcal{A} \subseteq \mathrm{Rec}$ is **maximally almost disjoint (MAD) among the recursive sets** if:
  1. every $A \in \mathcal{A}$ is infinite;
  2. for all distinct $A, B \in \mathcal{A}$, $|A \cap B| < \infty$ (almost disjoint);
  3. for every infinite recursive set $R \in \mathrm{Rec}$, there exists $A \in \mathcal{A}$ with $|R \cap A| = \infty$ (maximality among $\mathrm{Rec}$).
- The problem asks whether there exists a $\Pi^0_1$ class $C \subseteq 2^\omega$ such that $|C \cap \mathrm{Rec}| = \infty$ and $C \cap \mathrm{Rec}$ satisfies (1)–(3).

**Resolution:** **YES** — unconditionally proved below by an explicit computable binary tree $T \subseteq 2^{<\omega}$ whose path space $C = [T]$ satisfies every condition above (and in fact every $X \in C$, computable or not, is infinite, and every $A \in C \cap \mathrm{Rec}$ is an isolated path of $C$).

---

## 3. Complete Unconditional Proof

### Theorem
There exists a computable binary tree $T \subseteq 2^{<\omega}$ such that the $\Pi^0_1$ class $C = [T]$ satisfies:
1. Every $X \in C$ (in particular every $A \in C \cap \mathrm{Rec}$) is infinite.
2. $|C \cap \mathrm{Rec}| = \infty$.
3. Any two distinct $A, B \in C \cap \mathrm{Rec}$ satisfy $|A \cap B| < \infty$.
4. For every infinite recursive set $R \in \mathrm{Rec}$, there exists $A \in C \cap \mathrm{Rec}$ such that $|R \cap A| = \infty$.

### High-Level Architecture
Note why naive approaches fail:
- By Mathias's theorem, $C$ itself cannot be an almost disjoint family, so $C \setminus \mathrm{Rec}$ must be nonempty.
- By elementary diagonalization, no uniformly computable sequence $(A_e)_{e \in \omega}$ of recursive sets can be an infinite MAD family among $\mathrm{Rec}$.
- Any $\Pi^0_1$ class containing no finite sets forces every $X \in C$ to meet every interval of a computable partition of $\omega$.

Our construction combines four ingredients:
1. **Non-recursive $\Pi^0_1$ base tree $T_0$** (separating sets of computably inseparable c.e. sets $U, V$), satisfying $[T_0] \neq \emptyset$ and $[T_0] \cap \mathrm{Rec} = \emptyset$, with every $Y \in [T_0]$ infinite.
2. **Prefix-disjoint root glueing** attaching a countable family of computable subtrees $\{T_\gamma : \gamma \in \Gamma\}$ at pairwise incomparable roots $\rho_\gamma \notin T_0$ whose agreement with $T_0$ tends to $\infty$, guaranteeing $[T] = [T_0] \sqcup \bigsqcup_{\gamma \in \Gamma} [T_\gamma]$ and hence $[T] \cap \mathrm{Rec} = \bigsqcup_{\gamma \in \Gamma} ([T_\gamma] \cap \mathrm{Rec})$.
3. **True-path priority tree $\Gamma$ with exact-last-expansionary-stage guesses** ($\gamma \in (\{\infty\} \cup \omega)^{<\omega}$) and a **$\Pi^0_2$-gated PA-reset mechanism**:
   - Wrong finite-stage guesses kill $T_\gamma$ outright ($[T_\gamma] = \emptyset$).
   - Strategies that stop expanding (due to a false $\infty$-guess, non-total $\varphi_e$, finite $R_e$, or $R_e$ already covered by earlier active sets) remain trapped forever in a shifted copy of $T_0$, giving $[T_\gamma] \cap \mathrm{Rec} = \emptyset$.
   - Active strategies on the true path expand infinitely often, pruning at each expansionary stage $s_k$ to lock a unique prefix $\tau_k^* \in 2^{L_k}$ ($L_k \to \infty$), producing a unique isolated recursive path $A_\gamma = \bigcup_k \tau_k^*$ containing a strictly increasing sequence of witnesses $x_k \in R_e$.
4. **Block-flexible pigeonhole avoidance**: $\omega$ is computably partitioned into contiguous blocks $B_{\gamma, j}$ of width $|\gamma| + 2$. Each active ancestor $\gamma \upharpoonright i$ ($i \in I(\gamma)$, at most $|\gamma|$ ancestors) is spaced so that it hits at most one element of each block $B_{\gamma, j}$ above $|\rho_\gamma|$. Because $T_\gamma$ encodes each bit $1$ of $T_0$ by placing a single $1$ at *any* unkilled position in $B_{\gamma, j}$ and only locks up to the settled ancestor horizon $L_k \le M(\gamma, s_k)$, at least two positions in every block of the unlocked tail $[L_k, s_k)$ remain unkilled forever — ensuring $T_\gamma$ never dies while achieving exact disjointness $A_{\gamma \upharpoonright i} \cap A_\gamma \subseteq [0, |\rho_\gamma|)$.

---

### Step 1: The Base Tree $T_0$ and Root Glueing

Fix a standard computable enumeration $\{\varphi_e\}_{e \in \omega}$ of all partial computable functions $\omega \rightharpoonup \omega$, with stage-$s$ approximations $\varphi_{e, s}$ such that $\varphi_{e, s}(n) \downarrow \implies n < s$. Define the disjoint c.e. sets
$$U := \{ n \in \omega : \varphi_n(n) \downarrow = 0 \}, \qquad V := \{ n \in \omega : \varphi_n(n) \downarrow = 1 \},$$
with computable enumerations $U_s := \{ n < s : \varphi_{n, s}(n) \downarrow = 0 \}$ and $V_s := \{ n < s : \varphi_{n, s}(n) \downarrow = 1 \}$. By the standard diagonal argument, $U$ and $V$ are infinite and computably inseparable. Define the computable binary tree
$$T_0 := \bigl\{ \sigma \in 2^{<\omega} : \forall n < |\sigma|,\; (n \in U_{|\sigma|} \Rightarrow \sigma(n) = 1) \land (n \in V_{|\sigma|} \Rightarrow \sigma(n) = 0) \bigr\}.$$

**Lemma 1.** $T_0$ is a computable binary tree, $[T_0] \neq \emptyset$, $[T_0] \cap \mathrm{Rec} = \emptyset$, and every $Y \in [T_0]$ is infinite (and coinfinite).

*Proof.* Prefix closure follows from monotonicity $U_m \subseteq U_L$ and $V_m \subseteq V_L$ for $m \le L$. Since $U \cap V = \emptyset$, the characteristic function of $U$ lies in $[T_0]$, so $[T_0] \neq \emptyset$. Every $Y \in [T_0]$ separates $U$ from $V$ ($U \subseteq Y$ and $V \cap Y = \emptyset$), so $Y$ is non-recursive (computable inseparability) and infinite (since $U$ is infinite). $\square$

Next, let $\Gamma := (\{\infty\} \cup \omega)^{<\omega}$ be the countable set of finite tuples $\gamma = (a_0, \dots, a_{e-1})$ with $a_i \in \{\infty\} \cup \omega$. Fix a computable bijection $\langle \cdot \rangle : \Gamma \to \omega$ respecting proper prefixes:
$$\forall \gamma \in \Gamma,\; \forall i < |\gamma|, \qquad \langle \gamma \upharpoonright i \rangle < \langle \gamma \rangle.$$
(For instance, order $\Gamma$ first by $|\gamma| + \sum_{a_i \in \omega} (a_i + 1)$, breaking ties lexicographically with $\infty < 0 < 1 < \dots$.)

Since $U$ is infinite and c.e., compute a strictly increasing sequence of pairs $(u_c, t_c)_{c \in \omega}$ by setting:
- $(u_0, t_0)$ = the first pair found with $0 < u_0 < t_0$ and $u_0 \in U_{t_0}$;
- $(u_{c+1}, t_{c+1})$ = the first pair found with $t_c < u_{c+1} < t_{c+1}$ and $u_{c+1} \in U_{t_{c+1}}$.

Thus $0 < u_0 < t_0 < u_1 < t_1 < u_2 < t_2 < \dots$. For each $\gamma \in \Gamma$ with $c = \langle \gamma \rangle$:
- Let $\sigma_c \in T_0$ be the lexicographically least string in $T_0$ of length $u_c$ (exists since $[T_0] \neq \emptyset$).
- Define the **root prefix**
  $$\rho_\gamma := \sigma_c \;\widehat{\phantom{x}}\; 0^{t_c - u_c + 1} \in 2^{t_c + 1}, \qquad r_\gamma := |\rho_\gamma| = t_c + 1.$$

**Lemma 2 (Glueing Lemma).** Suppose for each $\gamma \in \Gamma$ we have a computable tree $T_\gamma \subseteq \{ \tau \in 2^{<\omega} : \rho_\gamma \preceq \tau \}$ (uniformly in $\gamma$), and define
$$T := T_0 \;\cup\; \bigcup_{\gamma \in \Gamma} \Bigl( \{ \rho_\gamma \upharpoonright m : m \le r_\gamma \} \;\cup\; T_\gamma \Bigr).$$
Then:
1. For every $\gamma \in \Gamma$, $\rho_\gamma \notin T_0$.
2. For all distinct $\gamma, \gamma' \in \Gamma$, $\rho_\gamma$ and $\rho_{\gamma'}$ are incomparable; in fact, no string $\tau \notin T_0$ can belong to both $\{ \rho_\gamma \upharpoonright m : m \le r_\gamma \} \cup T_\gamma$ and $\{ \rho_{\gamma'} \upharpoonright m : m \le r_{\gamma'} \} \cup T_{\gamma'}$.
3. $T$ is a computable binary tree.
4. $[T] = [T_0] \sqcup \bigsqcup_{\gamma \in \Gamma} [T_\gamma]$, and consequently $[T] \cap \mathrm{Rec} = \bigsqcup_{\gamma \in \Gamma} ([T_\gamma] \cap \mathrm{Rec})$.

*Proof.*
(1) Since $|\rho_\gamma| = t_c + 1 > t_c$, $u_c \in U_{t_c} \subseteq U_{t_c + 1}$, and $\rho_\gamma(u_c) = 0$, we have $\rho_\gamma \notin T_0$.

(2) Let $c = \langle \gamma \rangle < c' = \langle \gamma' \rangle$. Then $u_c < t_c < u_{c'}$. Any $\tau \in \{ \rho_{\gamma'} \upharpoonright m \} \cup T_{\gamma'}$ of length $> u_c$:
- if $|\tau| \le u_{c'}$, then $\tau \preceq \sigma_{c'} \in T_0$, so $\tau \in T_0$;
- if $|\tau| > u_{c'}$, then $\tau \upharpoonright u_{c'} = \sigma_{c'} \in T_0$ has length $u_{c'} > t_c$, and since $u_c \in U_{t_c} \subseteq U_{u_{c'}}$, we have $\tau(u_c) = \sigma_{c'}(u_c) = 1$.
Meanwhile, any $\tau \in \{ \rho_\gamma \upharpoonright m \} \cup T_\gamma$ with $\tau \notin T_0$ must have $|\tau| > u_c$ (since $\rho_\gamma \upharpoonright u_c = \sigma_c \in T_0$), and therefore satisfies $\tau(u_c) = \rho_\gamma(u_c) = 0$. Hence $\tau(u_c)$ disagrees, proving complete disjointness outside $T_0$ and pairwise incomparability of the roots.

(3) Prefix closure is immediate because $T_0$ and each $T_\gamma$ (with all prefixes of $\rho_\gamma$) are closed under prefixes. To decide computably whether $\tau \in 2^L$ belongs to $T$: first test $\tau \in T_0$; if not, compute $u_0 < u_1 < \dots$ until $u_c \ge L$. For every $\gamma$ with $\langle \gamma \rangle \ge c$, we have $u_{\langle \gamma \rangle} \ge L$, so $\rho_\gamma \upharpoonright L = \sigma_{\langle \gamma \rangle} \upharpoonright L \in T_0$ and no string of length $L$ outside $T_0$ can lie in $\{ \rho_\gamma \upharpoonright m \} \cup T_\gamma$. Thus we need only check the finitely many $\gamma$ with $\langle \gamma \rangle < c$.

(4) Clearly $[T_0] \cup \bigcup_\gamma [T_\gamma] \subseteq [T]$, and the summands are pairwise disjoint by (1)–(2). Conversely, let $X \in [T] \setminus [T_0]$. Then there exists a least $L$ such that $X \upharpoonright L \notin T_0$. By (2), there is a unique $\gamma \in \Gamma$ such that $X \upharpoonright L$ lies in $\{ \rho_\gamma \upharpoonright m \} \cup T_\gamma$. Since $X \upharpoonright M \notin T_0$ for every $M \ge L$ and $X \upharpoonright M$ extends $X \upharpoonright L$, by (2) every $X \upharpoonright M$ ($M \ge L$) must belong to the same branch, so $X \succ \rho_\gamma$ and $X \in [T_\gamma]$. Finally, $[T_0] \cap \mathrm{Rec} = \emptyset$ by Lemma 1. $\square$

Note also that $\langle \gamma \upharpoonright i \rangle < \langle \gamma \rangle$ implies $r_{\gamma \upharpoonright i} < r_\gamma$ for all $i < |\gamma|$.

---

### Step 2: Global Partition into Contiguous Blocks

Enumerate $\Gamma \times \omega$ via the Cantor pairing $m = \mathrm{pair}(\langle \gamma \rangle, j)$. Partition $\omega$ inductively into consecutive contiguous intervals $B_{\gamma, j}$ of length $|\gamma| + 2$:
$$p_0 := 0, \qquad p_{m+1} := p_m + (|\gamma_m| + 2), \qquad B_{\gamma_m, j_m} := [p_m, p_{m+1}),$$
where $(\langle \gamma_m \rangle, j_m) = \mathrm{unpair}(m)$. For each $\gamma \in \Gamma$, set $D_\gamma := \bigcup_{j \in \omega} B_{\gamma, j}$. Then:
- $\{ D_\gamma : \gamma \in \Gamma \}$ is a computable partition of $\omega$ into pairwise disjoint infinite sets;
- Each $B_{\gamma, j}$ is a contiguous interval of width $|\gamma| + 2$ with $\max(B_{\gamma, j}) < \min(B_{\gamma, j+1})$;
- Every $x \in \omega$ lies in a unique block $B_{\mathrm{block}(x)}$ computable from $x$.

Say that $s \in \omega$ is **non-straddling for $\gamma$** if no $j \in \omega$ satisfies $\min(B_{\gamma, j}) < s \le \max(B_{\gamma, j})$. For any $M \in \omega$, define $\Lambda_\gamma(M)$ to be the largest non-straddling integer $\le M$ for $\gamma$: explicitly, if some (unique) block $B_{\gamma, j}$ straddles $M$, set $\Lambda_\gamma(M) := \min(B_{\gamma, j})$; otherwise set $\Lambda_\gamma(M) := M$. Note that $M - (|\gamma| + 1) \le \Lambda_\gamma(M) \le M$, so $\Lambda_\gamma(M) \to \infty$ as $M \to \infty$.

---

### Step 3: Stage-by-Stage Construction of $T_\gamma$

For each $\gamma = (a_0, \dots, a_{e-1}) \in \Gamma$ of level $e = |\gamma|$, put
$$I(\gamma) := \{ i < e : a_i = \infty \}, \qquad Z(\gamma) := \{ i < e : a_i \in \omega \}.$$
We define, by primary recursion on stage $s \in \omega$ and secondary recursion on level $e = 0, 1, 2, \dots$ (for all $\gamma$ with $r_\gamma \le s$):
- a Boolean $\mathrm{alive}(\gamma, s)$,
- a strictly increasing list of **expansionary stages** $s_0^{(\gamma)} < \dots < s_{k-1}^{(\gamma)} \le s$ (with $s_{-1}^{(\gamma)} := r_\gamma$),
- locked prefixes $\rho_\gamma = \tau_{-1}^{(\gamma)} \prec \tau_0^{(\gamma)} \prec \dots \prec \tau_{k-1}^{(\gamma)}$ of lengths $r_\gamma = L_{-1}^{(\gamma)} < L_0^{(\gamma)} < \dots < L_{k-1}^{(\gamma)}$,
- current locked length $L_{\mathrm{cur}}(\gamma, s) := L_{k-1}^{(\gamma)}$ (or $0$ if $k = 0$) and current locked string $\tau_{\mathrm{cur}}^{(\gamma)} := \tau_{k-1}^{(\gamma)}$,
- and the finite level-$s$ slice $T_\gamma(s) \subseteq 2^s$.

Let $\gamma$ be at stage $s \ge r_\gamma$, currently in **phase $k \ge 0$** (meaning $k$ expansionary stages $s_0^{(\gamma)} < \dots < s_{k-1}^{(\gamma)} < s$ have occurred prior to stage $s$, with $s_{\mathrm{prev}} := s_{k-1}^{(\gamma)}$ and $L_{\mathrm{prev}} := L_{k-1}^{(\gamma)}$).

1. **($Z$-consistency check).** Set $\mathrm{alive}(\gamma, s) := \mathrm{True}$ iff for every $i \in Z(\gamma)$:
   - if $0 < a_i \le s$, then $a_i$ was an expansionary stage of $\gamma \upharpoonright i$;
   - no stage $t$ with $a_i < t \le s$ was an expansionary stage of $\gamma \upharpoonright i$.
   If $\mathrm{alive}(\gamma, s) = \mathrm{False}$, set $T_\gamma(s) := \emptyset$ and terminate stage $s$ for $\gamma$.
   If $s = r_\gamma$ and $\mathrm{alive}(\gamma, r_\gamma) = \mathrm{True}$, set $T_\gamma(r_\gamma) := \{ \rho_\gamma \}$ and terminate stage $r_\gamma$ for $\gamma$.

2. **(Ancestor horizon).** For $s > r_\gamma$, define
   $$M(\gamma, s) := \begin{cases} s & \text{if } I(\gamma) = \emptyset, \\ \min_{i \in I(\gamma)} L_{\mathrm{cur}}(\gamma \upharpoonright i, s) & \text{if } I(\gamma) \neq \emptyset. \end{cases}$$
   Notice that since every ancestor $\gamma \upharpoonright i$ ($i < e$) has already been evaluated at stage $s$, $M(\gamma, s)$ is well-defined and nondecreasing in $s$, with $M(\gamma, s) \le s$.

3. **(Pre-pruning growth $T_\gamma^{\mathrm{pre}}(s)$).** Let $J_k := \min \{ j \in \omega : \min(B_{\gamma, j}) \ge s_{\mathrm{prev}} \}$, and call $\{ B_{\gamma, J_k + r} : r \in \omega \}$ the **phase-$k$ blocks**. Define $T_\gamma^{\mathrm{pre}}(s)$ to be the set of all $\tau \in 2^s$ satisfying:
   - **(Prefix)** $\tau \upharpoonright (s-1) \in T_\gamma(s-1)$;
   - **(Ancestor avoidance on $[L_{\mathrm{prev}}, s)$)** For every $n \in [L_{\mathrm{prev}}, s)$ and every $i \in I(\gamma)$: if $n < L_{\mathrm{cur}}(\gamma \upharpoonright i, s)$ and $\tau_{\mathrm{cur}}^{(\gamma \upharpoonright i)}(n) = 1$, then $\tau(n) = 0$;
   - **(Phase-$k$ $T_0$-base + at-most-one exception)** There exists a **base string** $u \in 2^s$ such that:
     - $u \upharpoonright s_{\mathrm{prev}} = \tau \upharpoonright s_{\mathrm{prev}}$;
     - $u(n) = 0$ for all $n \in [s_{\mathrm{prev}}, s) \setminus \bigcup_{r \ge 0} B_{\gamma, J_k + r}$;
     - for every $r \ge 0$ with $B_{\gamma, J_k + r} \cap [s_{\mathrm{prev}}, s) \neq \emptyset$, $\sum_{n \in B_{\gamma, J_k + r} \cap [s_{\mathrm{prev}}, s)} u(n) \le 1$;
     - letting $m(s) := |\{ r \ge 0 : \max(B_{\gamma, J_k + r}) < s \}|$, the block-bit string $Y_k(u) \in 2^{m(s)}$ defined by $Y_k(u)(r) := \sum_{n \in B_{\gamma, J_k + r}} u(n)$ satisfies $Y_k(u) \in T_0$;
     - $|\{ n \in [s_{\mathrm{prev}}, s) : \tau(n) \neq u(n) \}| \le 1$, and any position $x$ with $\tau(x) \neq u(x)$ satisfies $\tau(x) = 1$ and $u(x) = 0$.

4. **(Expansionary stage & pruning).** Let $L(s) := \Lambda_\gamma(M(\gamma, s))$. Stage $s$ is the **$k$-th expansionary stage** $s_k^{(\gamma)}$ of $\gamma$ iff:
   - (E1) $s$ is non-straddling for $\gamma$;
   - (E2) $L(s) > s_{\mathrm{prev}}$;
   - (E3) $\varphi_{e, s}(n) \downarrow \in \{0, 1\}$ for all $n \le k$;
   - (E4) there exists $x \in [s_{\mathrm{prev}}, L(s))$ such that $\varphi_{e, s}(x) \downarrow = 1$, $\tau_{\mathrm{cur}}^{(\gamma \upharpoonright i)}(x) = 0$ for every $i \in I(\gamma)$ (well-defined since $x < L(s) \le M(\gamma, s)$), and $s > \max(B_{\mathrm{block}(x)})$.

   If (E1)–(E4) hold:
   - Let $x_k^{(\gamma)}$ be the least $x$ witnessing (E4).
   - Set $s_k^{(\gamma)} := s$ and $L_k^{(\gamma)} := L(s)$.
   - Let $V_k \subseteq T_\gamma^{\mathrm{pre}}(s)$ be the set of all $\tau \in T_\gamma^{\mathrm{pre}}(s)$ such that $\tau(x_k^{(\gamma)}) = 1$ and $\tau$ admits a base string $u$ (as in Step 3) agreeing with $\tau$ on **all** of $[s_{\mathrm{prev}}, s) \setminus \{x_k^{(\gamma)}\}$.
   - (By Lemma 4 below, $V_k \neq \emptyset$.) Let $\tau_k^{(\gamma)} \in 2^{L_k^{(\gamma)}}$ be the lexicographically least string in $\{ \tau \upharpoonright L_k^{(\gamma)} : \tau \in V_k \}$.
   - Define
     $$T_\gamma(s) := \bigl\{ \tau \in V_k : \tau \upharpoonright L_k^{(\gamma)} = \tau_k^{(\gamma)} \bigr\},$$
     and advance $\gamma$ to phase $k + 1$.

   Otherwise, set $T_\gamma(s) := T_\gamma^{\mathrm{pre}}(s)$ and remain in phase $k$.

Finally, set $T_\gamma := \bigcup_{s \ge r_\gamma} T_\gamma(s)$, and glue $T$ as in Lemma 2. Every step is finite and uniform in $(\gamma, s)$, so $T$ is a computable binary tree and $C := [T]$ is a $\Pi^0_1$ class.

---

### Step 4: Verification Lemmas

**Lemma 3 (Single-Hit-Per-Block Invariant).** Let $\gamma_1, \gamma_2 \in \Gamma$ be distinct strategies with $r_{\gamma_1} < r_{\gamma_2}$ (in particular whenever $\gamma_1 = \gamma_2 \upharpoonright i$ for $i < |\gamma_2|$). For every stage $s$ at which $\gamma_1$ has locked prefix $\tau_{\mathrm{cur}}^{(\gamma_1)}$ of length $L$ and every block $B_{\gamma_2, j} \subseteq [r_{\gamma_2}, L)$,
$$\sum_{n \in B_{\gamma_2, j}} \tau_{\mathrm{cur}}^{(\gamma_1)}(n) \;\le\; 1.$$

*Proof.* Every $n \in [r_{\gamma_1}, L)$ lies in $[s_{m-1}^{(\gamma_1)}, s_m^{(\gamma_1)})$ for a unique phase $m \ge 0$ of $\gamma_1$ that has completed by stage $s$. Because $\tau_{\mathrm{cur}}^{(\gamma_1)} \upharpoonright s_m^{(\gamma_1)}$ extends into $T_{\gamma_1}(s_m^{(\gamma_1)}) \subseteq V_m$, it agrees on $[s_{m-1}^{(\gamma_1)}, s_m^{(\gamma_1)}) \setminus \{x_m^{(\gamma_1)}\}$ with a base string $u$ that vanishes outside $D_{\gamma_1}$. Since $B_{\gamma_2, j} \subseteq D_{\gamma_2}$ is disjoint from $D_{\gamma_1}$ and $\min(B_{\gamma_2, j}) \ge r_{\gamma_2} > r_{\gamma_1}$, any $n \in B_{\gamma_2, j}$ with $\tau_{\mathrm{cur}}^{(\gamma_1)}(n) = 1$ must equal $x_m^{(\gamma_1)}$ for some completed phase $m$. By condition (E4), $s_m^{(\gamma_1)} > \max(B_{\mathrm{block}(x_m^{(\gamma_1)})}) = \max(B_{\gamma_2, j})$. All later witnesses satisfy $x_{m'}^{(\gamma_1)} \ge s_{m'-1}^{(\gamma_1)} \ge s_m^{(\gamma_1)} > \max(B_{\gamma_2, j})$, so no other witness of $\gamma_1$ can lie in $B_{\gamma_2, j}$. $\square$

**Lemma 4 (Block-Flexibility Invariant & Non-Emptiness of $V_k$).** Let $\gamma \in \Gamma$ of level $e = |\gamma|$ be alive at stage $s \ge r_\gamma$.
- *(Block-Flexibility at phase boundary $s_{k-1}^{(\gamma)}$)*: For every $k \ge 0$, if phase $k-1$ completed (or $k=0$, where $[L_{-1}^{(\gamma)}, s_{-1}^{(\gamma)}) = \emptyset$), there exists a fixed block-bit pattern $w_{k-1} \in \{0, 1\}^{\mathcal{B}_{k-1}}$ on the set $\mathcal{B}_{k-1}$ of blocks $B_{\gamma, j} \subseteq [L_{k-1}^{(\gamma)}, s_{k-1}^{(\gamma)})$ such that **every** string $\eta \in 2^{s_{k-1}^{(\gamma)}}$ extending $\tau_{k-1}^{(\gamma)}$ which is $0$ outside $\bigcup \mathcal{B}_{k-1}$, has $0$ ones in $B$ when $w_{k-1}(B)=0$, and places a single $1$ at any position $p \in B$ unkilled by ancestors up to stage $s_{k-1}^{(\gamma)}$ when $w_{k-1}(B)=1$, belongs to $T_\gamma(s_{k-1}^{(\gamma)})$.
- *(Liveness & $V_k \neq \emptyset$)*: For every stage $s$ during phase $k$ while $\gamma$ is alive, $T_\gamma^{\mathrm{pre}}(s) \neq \emptyset$; and if (E1)–(E4) hold at $s = s_k^{(\gamma)}$, then $V_k \neq \emptyset$ and Block-Flexibility holds at $s_k^{(\gamma)}$.

*Proof.* By induction on $k \ge 0$. For $k = 0$, $[L_{-1}^{(\gamma)}, s_{-1}^{(\gamma)}) = \emptyset$ and $T_\gamma(r_\gamma) = \{\rho_\gamma\}$, so Block-Flexibility holds vacuously.

Assume Block-Flexibility holds at $s_{\mathrm{prev}} = s_{k-1}^{(\gamma)}$, and let $s > s_{\mathrm{prev}}$ be any stage in phase $k$ (including possibly $s = s_k^{(\gamma)}$) while $\gamma$ is alive.
1. On $[L_{\mathrm{prev}}, s_{\mathrm{prev}})$: For each block $B \in \mathcal{B}_{k-1}$ with $w_{k-1}(B) = 1$, $|B| = e + 2$, and by Lemma 3 each of the $|I(\gamma)| \le e$ ancestors $\gamma \upharpoonright i$ ($i \in I(\gamma)$) has locked at most one $1$ inside $B$ by stage $s$. Hence at least $2$ positions in $B$ remain unkilled up to stage $s$. Picking one such unkilled position in each such block yields a string $\eta \in T_\gamma(s_{\mathrm{prev}})$ extending $\tau_{k-1}^{(\gamma)}$ that avoids all ancestor $1$'s locked up to stage $s$ (and hence up to every intermediate stage $t \in (s_{\mathrm{prev}}, s]$).
2. On $[s_{\mathrm{prev}}, s)$: Pick any infinite path $Y \in [T_0]$ (which exists by Lemma 1). Define a base string $u \in 2^s$ extending $\eta$ by setting $u = 0$ outside $\bigcup_{r \ge 0} B_{\gamma, J_k + r}$, and on each block $B_{\gamma, J_k + r}$ intersecting $[s_{\mathrm{prev}}, s)$: if $Y(r) = 0$, set $u = 0$ on the block; if $Y(r) = 1$, pick any position $p \in B_{\gamma, J_k + r}$ not locked to $1$ by any ancestor up to stage $s$ (at least $2$ exist by Lemma 3!) and set $u(p) = 1$ (and $0$ elsewhere in the block; if $s$ is inside the block, restrict to $[s_{\mathrm{prev}}, s)$).
3. If $s = s_k^{(\gamma)}$ with witness $x_k \in [s_{\mathrm{prev}}, L_k^{(\gamma)})$: define $\tau \in 2^s$ to equal $u$ except set $\tau(x_k) = 1$. (If $s$ is not expansionary, simply set $\tau = u$.)
   - Since $x_k < L_k^{(\gamma)} \le M(\gamma, s)$ and $\tau_{\mathrm{cur}}^{(\gamma \upharpoonright i)}(x_k) = 0$ for all $i \in I(\gamma)$, $\tau$ avoids all ancestor $1$'s locked up to stage $s$ (and hence at every intermediate stage $t \le s$).
   - At every $t \in (s_{\mathrm{prev}}, s]$, $Y_k(u \upharpoonright t)$ is a prefix of $Y \in [T_0]$, hence lies in $T_0$, and $\tau \upharpoonright t$ differs from $u \upharpoonright t$ at most at $x_k$.
   - By induction on $t = s_{\mathrm{prev}} + 1, \dots, s$, $\tau \upharpoonright t \in T_\gamma(t)$, so $\tau \in T_\gamma^{\mathrm{pre}}(s)$, and when $s = s_k^{(\gamma)}$, $\tau \in V_k$ (so $V_k \neq \emptyset$).
4. Finally, at $s = s_k^{(\gamma)}$, pick any representative $\tau^{(0)} \in T_\gamma(s)$ with base string $u^{(0)}$ agreeing with $\tau^{(0)}$ on $[s_{\mathrm{prev}}, s) \setminus \{x_k\}$. Since $x_k < L_k^{(\gamma)}$, $\tau^{(0)} = u^{(0)}$ on $[L_k^{(\gamma)}, s)$, and since neither $L_k^{(\gamma)}$ nor $s$ straddles any block of $D_\gamma$, the blocks in $[L_k^{(\gamma)}, s)$ are complete phase-$k$ blocks. Letting $w_k(B) := \sum_{n \in B} u^{(0)}(n) \in \{0, 1\}$, moving the single $1$ inside any block $B \subseteq [L_k^{(\gamma)}, s)$ with $w_k(B) = 1$ to any other unkilled position in $B$ leaves $\tau^{(0)} \upharpoonright L_k^{(\gamma)} = \tau_k^{(\gamma)}$ and $Y_k(u^{(0)}) \in T_0$ completely unchanged, and preserves membership in $T_\gamma(t)$ for all $t \in (s_{\mathrm{prev}}, s]$. Thus every such variant lies in $T_\gamma(s)$, proving Block-Flexibility at $s_k^{(\gamma)}$. $\square$

**Lemma 5 (Dichotomy for $[T_\gamma]$).** For every $\gamma \in \Gamma$:
1. If $\mathrm{alive}(\gamma, s) = \mathrm{False}$ for some $s$, then $[T_\gamma] = \emptyset$.
2. If $\mathrm{alive}(\gamma, s) = \mathrm{True}$ for all $s \ge r_\gamma$ and $\gamma$ has **finitely many** expansionary stages, then $[T_\gamma] \neq \emptyset$, every $X \in [T_\gamma]$ is infinite, and $[T_\gamma] \cap \mathrm{Rec} = \emptyset$.
3. If $\mathrm{alive}(\gamma, s) = \mathrm{True}$ for all $s \ge r_\gamma$ and $\gamma$ has **infinitely many** expansionary stages $s_0^{(\gamma)} < s_1^{(\gamma)} < \dots$, then $[T_\gamma] = \{ A_\gamma \}$ is a singleton where $A_\gamma := \bigcup_{k=0}^\infty \tau_k^{(\gamma)} \in \mathrm{Rec}$ is infinite and contains $\{ x_k^{(\gamma)} : k \in \omega \} \subseteq \{ n : \varphi_{|\gamma|}(n) = 1 \}$.

*Proof.*
(1) Immediate since $T_\gamma(s) = \emptyset$.

(2) Suppose $\gamma$ stays alive forever and enters a final phase $k$ at stage $s_{\mathrm{prev}} = s_{k-1}^{(\gamma)}$ from which it never expands again. By Lemma 4, $T_\gamma(s) \neq \emptyset$ for all $s \ge r_\gamma$, so by König's Lemma $[T_\gamma] \neq \emptyset$. Let $X \in [T_\gamma]$. For every $s > s_{\mathrm{prev}}$, $X \upharpoonright s \in T_\gamma(s)$ admits a base string $u_s$ differing from $X \upharpoonright s$ at most at one position $x_s \in [s_{\mathrm{prev}}, s)$. By compactness (pigeonhole on the at-most-one exception position, or taking a convergent subsequence of $u_s$), there exists $U^* \in 2^\omega$ differing from $X$ on $[s_{\mathrm{prev}}, \infty)$ in at most one bit such that $Y(r) := \sum_{n \in B_{\gamma, J_k + r}} U^*(n) \in \{0, 1\}$ satisfies $Y \upharpoonright m \in T_0$ for all $m \in \omega$, i.e., $Y \in [T_0]$.
- By Lemma 1, $Y$ has infinitely many $1$'s, so $U^*$ (and hence $X$) is infinite.
- Since the block partition $\{ B_{\gamma, J_k + r} \}_{r \in \omega}$ is computable, $U^*$ computes $Y$. If $X \in \mathrm{Rec}$, then $U^* \in \mathrm{Rec}$ (differing from $X$ in at most one bit), so $Y \in [T_0] \cap \mathrm{Rec}$, contradicting Lemma 1. Hence $[T_\gamma] \cap \mathrm{Rec} = \emptyset$.

(3) If $\gamma$ has infinitely many expansionary stages $s_0^{(\gamma)} < s_1^{(\gamma)} < \dots$, then by (E2) we have $L_k^{(\gamma)} > s_{k-1}^{(\gamma)} \ge L_{k-1}^{(\gamma)}$, so $L_k^{(\gamma)} \to \infty$. At stage $s_k^{(\gamma)}$, every node in $T_\gamma(s_k^{(\gamma)})$ extends the unique prefix $\tau_k^{(\gamma)} \in 2^{L_k^{(\gamma)}}$, and $\tau_{k-1}^{(\gamma)} \prec \tau_k^{(\gamma)}$. Hence every infinite path of $T_\gamma$ equals $A_\gamma := \bigcup_k \tau_k^{(\gamma)}$, and by König's Lemma (since $T_\gamma(s) \neq \emptyset$ for all $s$ by Lemma 4) $[T_\gamma] = \{ A_\gamma \}$. Because $A_\gamma$ is the unique infinite path of the computable binary tree $T_\gamma$ (or directly by computing $s_k^{(\gamma)}$ until $L_k^{(\gamma)} > n$), $A_\gamma \in \mathrm{Rec}$. Finally, $A_\gamma(x_k^{(\gamma)}) = \tau_k^{(\gamma)}(x_k^{(\gamma)}) = 1$ with $x_0^{(\gamma)} < x_1^{(\gamma)} < \dots$, so $A_\gamma$ is infinite and $\{ x_k^{(\gamma)} : k \in \omega \} \subseteq \{ n : \varphi_{|\gamma|}(n) = 1 \}$. $\square$

**Lemma 6 (True-Path Structure & Pairwise Almost Disjointness).**
Define the **true path** $(\gamma_{\mathrm{true}}^{(e)})_{e \in \omega}$ inductively by $\gamma_{\mathrm{true}}^{(0)} := ()$, and
$$\gamma_{\mathrm{true}}^{(e+1)} := \begin{cases} \gamma_{\mathrm{true}}^{(e)} \widehat{\phantom{x}} \infty & \text{if } \gamma_{\mathrm{true}}^{(e)} \text{ has infinitely many expansionary stages}, \\ \gamma_{\mathrm{true}}^{(e)} \widehat{\phantom{x}} m & \text{if } \gamma_{\mathrm{true}}^{(e)} \text{ has last expansionary stage } m \text{ (or } m=0 \text{ if none)}. \end{cases}$$
Then:
1. Every $\gamma \in \Gamma$ with $[T_\gamma] \cap \mathrm{Rec} \neq \emptyset$ lies on the true path (i.e., $\gamma = \gamma_{\mathrm{true}}^{(|\gamma|)}$) and has infinitely many expansionary stages.
2. For any two distinct $A, B \in C \cap \mathrm{Rec}$, $|A \cap B| < \infty$.

*Proof.*
(1) Let $\gamma \in \Gamma$ satisfy $[T_\gamma] \cap \mathrm{Rec} \neq \emptyset$. By Lemma 5, $\gamma$ stays alive forever and has infinitely many expansionary stages. We prove $\gamma \upharpoonright i = \gamma_{\mathrm{true}}^{(i)}$ for all $i \le |\gamma|$ by induction on $i$. Assume $\delta := \gamma \upharpoonright i = \gamma_{\mathrm{true}}^{(i)}$ with $i < |\gamma|$, and let $a = \gamma(i)$.
- If $a = \infty$, then $i \in I(\gamma)$. Since $\gamma$ expands infinitely often, $L_k^{(\gamma)} \le M(\gamma, s_k^{(\gamma)}) \le L_{\mathrm{cur}}(\delta, s_k^{(\gamma)})$ with $L_k^{(\gamma)} \to \infty$, so $\delta$ must also expand infinitely often. Thus $\gamma_{\mathrm{true}}^{(i+1)} = \delta \widehat{\phantom{x}} \infty = \gamma \upharpoonright (i+1)$.
- If $a = m \in \omega$, then $i \in Z(\gamma)$. Since $\gamma$ stays alive forever: if $m > 0$, then $m$ must be an expansionary stage of $\delta$; and for all $t > m$, $t$ cannot be an expansionary stage of $\delta$. Thus $m$ is the exact last expansionary stage of $\delta$ (or $0$ if $\delta$ has none), so $\gamma_{\mathrm{true}}^{(i+1)} = \delta \widehat{\phantom{x}} m = \gamma \upharpoonright (i+1)$.

(2) Let $A, B \in C \cap \mathrm{Rec}$ be distinct. By Lemma 2(4) and Lemma 5, $A = A_{\gamma_1}$ and $B = A_{\gamma_2}$ for distinct $\gamma_1, \gamma_2$ on the true path, both expanding infinitely often. Without loss of generality $|\gamma_1| < |\gamma_2|$, so $\gamma_1 = \gamma_2 \upharpoonright i$ with $i \in I(\gamma_2)$. For any $n \ge r_{\gamma_2}$, let $k \ge 0$ be such that $n \in [L_{k-1}^{(\gamma_2)}, L_k^{(\gamma_2)})$. At stage $s_k^{(\gamma_2)}$, we have $n < L_k^{(\gamma_2)} \le M(\gamma_2, s_k^{(\gamma_2)}) \le L_{\mathrm{cur}}(\gamma_1, s_k^{(\gamma_2)})$, so $A_{\gamma_1}(n) = \tau_{\mathrm{cur}}^{(\gamma_1)}(n)$ is already locked; by the ancestor-avoidance rule in Step 3, $A_{\gamma_1}(n) = 1 \implies \tau_k^{(\gamma_2)}(n) = 0 \implies A_{\gamma_2}(n) = 0$. Therefore
$$A_{\gamma_1} \cap A_{\gamma_2} \;\subseteq\; [0, r_{\gamma_2}),$$
which is finite. $\square$

**Lemma 7 (Maximality among $\mathrm{Rec}$ and Infinitude).**
1. For every infinite recursive set $R \in \mathrm{Rec}$, there exists $A \in C \cap \mathrm{Rec}$ such that $|R \cap A| = \infty$.
2. $|C \cap \mathrm{Rec}| = \infty$.

*Proof.*
(1) Choose $e \in \omega$ such that $\varphi_e = \chi_R$ is the total computable characteristic function of $R$, and let $\gamma := \gamma_{\mathrm{true}}^{(e)}$. By definition of the true path, $\gamma$ stays alive forever and every $i \in I(\gamma)$ has $\gamma \upharpoonright i$ expanding infinitely often, whence $L_{\mathrm{cur}}(\gamma \upharpoonright i, s) \to \infty$ as $s \to \infty$; since $I(\gamma)$ is finite, $M(\gamma, s) \to \infty$ and therefore $L(s) = \Lambda_\gamma(M(\gamma, s)) \to \infty$.

If $|R \cap A_{\gamma \upharpoonright i}| = \infty$ for some $i \in I(\gamma)$, then $A_{\gamma \upharpoonright i} \in C \cap \mathrm{Rec}$ already witnesses the claim. Otherwise, $R \setminus \bigcup_{i \in I(\gamma)} A_{\gamma \upharpoonright i}$ is infinite. We show by induction on $k \ge 0$ that $\gamma$ has a $k$-th expansionary stage $s_k^{(\gamma)}$: given $s_{\mathrm{prev}} = s_{k-1}^{(\gamma)}$, pick $x \ge s_{\mathrm{prev}}$ in $R \setminus \bigcup_{i \in I(\gamma)} A_{\gamma \upharpoonright i}$. Because $\varphi_e$ is total, there is a stage $s^*$ such that $\varphi_{e, s^*}(n) \downarrow \in \{0, 1\}$ for all $n \le k$ and $\varphi_{e, s^*}(x) \downarrow = 1$. Because $L(s) \to \infty$ and there are infinitely many non-straddling stages for $\gamma$, there exists a non-straddling stage $s \ge \max(s^*, \max(B_{\mathrm{block}(x)}) + 1)$ with $L(s) > \max(s_{\mathrm{prev}}, x)$. At the least such stage $s$ (or earlier), conditions (E1)–(E4) hold, producing $s_k^{(\gamma)}$. Hence $\gamma$ has infinitely many expansionary stages. By Lemma 5(3), $A_\gamma \in C \cap \mathrm{Rec}$ contains the infinite set $\{ x_k^{(\gamma)} : k \in \omega \} \subseteq R$, so $|R \cap A_\gamma| = \infty$.

(2) Suppose for contradiction that $C \cap \mathrm{Rec} = \{ A_{\gamma_1}, \dots, A_{\gamma_N} \}$ is finite. Choose any strategy $\gamma^* \in \Gamma \setminus \{\gamma_1, \dots, \gamma_N\}$ of level $e^* = |\gamma^*| \ge N$ with $r_{\gamma^*} > \max_{1 \le m \le N} r_{\gamma_m}$. For every block $B_{\gamma^*, j} \subseteq [r_{\gamma^*}, \infty)$ (width $e^* + 2 \ge N + 2$), Lemma 3 implies that each $A_{\gamma_m}$ contains at most one element of $B_{\gamma^*, j}$. Hence every such block contains at least two elements of the recursive set $R := \omega \setminus \bigcup_{m=1}^N A_{\gamma_m}$. Thus $R$ is an infinite recursive set disjoint from every member of $C \cap \mathrm{Rec}$, contradicting (1). Therefore $|C \cap \mathrm{Rec}| = \infty$. $\square$

Combining Lemmas 1, 2, 5, 6, and 7 completes the unconditional proof of the Theorem. $\blacksquare$

---

## 4. Lean 4 Formalization Blueprint

A complete sorry-free Lean 4 / Mathlib formalization decomposes cleanly into six modules (no new axioms beyond standard `propext`, `Classical.choice`, `Quot.sound`):

1. **`BaseTree.lean`:**
   - Use Mathlib's `Nat.Partrec.Code` (`Computability.PartrecCode`) for the computable enumeration $\varphi_e$ and step-indexed evaluator `evaln`.
   - Define `U_s`, `V_s`, computable tree `T0 : List Bool → Bool` (decidable predicate closed under prefixes), prove `T0_nonempty_paths`, `T0_no_computable_path` (via diagonalization on `Nat.Partrec.Code`), and `T0_paths_infinite`.
2. **`Glueing.lean`:**
   - Define `Strategy := List (Option Nat)` (`none` = $\infty$, `some m` = finite last stage $m$), computable prefix-monotone encoding `encodeStrategy : Strategy → Nat`, and strictly increasing `u_c, t_c` via `Nat.find` on unboundedness of `U`.
   - Define `rootPrefix : Strategy → List Bool` and prove Lemma 2 (`glue_computable`, `glue_disjoint_outside_T0`, `glue_paths_decomp`).
3. **`BlockPartition.lean`:**
   - Define contiguous block intervals `blockOf : Strategy → Nat → Finset Nat` via `Nat.pair` / `Nat.unpair`, width `γ.length + 2`, non-straddling boundary `Λ_γ`, and prove disjointness and computability of `blockContaining : Nat → Strategy × Nat`.
4. **`StrategyTree.lean`:**
   - Define the mutual/well-founded computable recursion `evalStage (s : Nat) (γ : Strategy)` by lexicographic recursion on `(s, γ.length)` computing `(alive, expStages, lockedPrefix, nodes)`.
   - Prove `single_hit_per_block` (Lemma 3) and `block_flexibility_and_liveness` (Lemma 4) by strong induction on phase $k$.
5. **`DichotomyAndTruePath.lean`:**
   - Prove `strategy_dichotomy` (Lemma 5) using König's Lemma on `2^ω` (`CompactSpace` / `IsCompact` on `ℕ → Bool`) and computability of block-sum decoding.
   - Define `truePath : Nat → Strategy` (classically) and prove `rec_paths_on_truePath` and `pairwise_almost_disjoint` (Lemma 6).
6. **`MainTheorem.lean`:**
   - Prove `maximality_among_rec` and `infinite_rec_intersection` (Lemma 7), concluding:
     ```lean
     theorem arxm_30015_nies_problem_2_3 :
         ∃ T : List Bool → Bool,
           Computable T ∧ IsTree T ∧
           Set.Infinite { A : ℕ → Bool | IsPath T A ∧ Computable A } ∧
           (∀ A, IsPath T A → Computable A → Set.Infinite { n | A n = true }) ∧
           (∀ A B, IsPath T A → IsPath T B → Computable A → Computable B → A ≠ B →
             Set.Finite { n | A n = true ∧ B n = true }) ∧
           (∀ R : ℕ → Bool, Computable R → Set.Infinite { n | R n = true } →
             ∃ A, IsPath T A ∧ Computable A ∧ Set.Infinite { n | R n = true ∧ A n = true })
     ```

---

## 5. Executable Verification Summary

Standalone stdlib-only verifier [`verify.py`]() implements the exact computable tree construction $T = T_0 \cup \bigcup_\gamma T_\gamma$ with delayed-enumeration $T_0$ (having genuine dead ends) and verifies all 8 structural invariants (prefix-disjoint root glueing, prefix closure, block-flexibility at every expansionary stage, single-hit-per-block, exact ancestor-descendant disjointness above $r_{\mathrm{desc}}$, false $Z$-guess killing for both $0$ and wrong nonzero guesses, false $I$-guess freezing, and ancestor-in-descendant-column stress tests).

Command: `python -O -W error verify.py` (exit code `0`, ~2s):
```text
[OK] Suite A0 (root glueing on sparse delayed T_0): 8 pairwise incomparable roots (lengths [3, 7, 14, 21, 30, 39, 51, 63])
[OK] Suite A (exact full-tree simulation to s=60, partial m*=13) PASSED:
     gamma=()                   alive=True  dead@None exp=[5, 7, 10, 13, 15, 19, 22, 25, 27, 32, 36, 39, 42, 44, 49, 54, 58] wit=[4, 6, 8, 10, 14, 16, 20, 22, 26, 28, 32, 36, 40, 42, 44, 50, 54] L=58
     gamma=(None,)              alive=True  dead@None exp=[9, 13, 17, 21, 25, 29, 33, 37, 42, 47, 51, 55, 59] wit=[5, 9, 13, 17, 21, 25, 29, 33, 37, 43, 47, 51, 55] L=58
     gamma=(0,)                 alive=False dead@7    exp=[]                               wit=[] L=7
     gamma=(None, None)         alive=True  dead@None exp=[13]                             wit=[11] L=13
     gamma=(None, None, None)   alive=True  dead@None exp=[13]                             wit=[12] L=13
     gamma=(None, None, 0)      alive=False dead@13   exp=[]                               wit=[] L=13
     gamma=(None, None, 12)     alive=False dead@15   exp=[]                               wit=[] L=15
     gamma=(None, None, 13)     alive=True  dead@None exp=[21, 25, 33, 37, 42, 51, 55, 59] wit=[18, 23, 27, 34, 38, 45, 52, 56] L=58
[OK] Suite B (ancestor-in-descendant-column & finite-set stress test to s=60) PASSED:
     A_() witnesses inside D_(None, 0): [7, 21, 37, 55]
     gamma=()                   alive=True  exp=[11, 25, 41, 59]                 wit=[7, 21, 37, 55] L=59
     gamma=(None,)              alive=True  exp=[]                               wit=[] L=5
     gamma=(None, 0)            alive=True  exp=[11, 25, 41, 59]                 wit=[8, 11, 25, 41] L=59
     gamma=(None, 0, None)      alive=True  exp=[11, 25, 41, 59]                 wit=[9, 12, 27, 42] L=59
[ALL CHECKS PASSED]
```

---

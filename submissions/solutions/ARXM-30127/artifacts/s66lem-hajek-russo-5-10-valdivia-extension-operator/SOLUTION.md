# [ARXM-30127] Solution: Unconditional ZFC Disproof of Hajek-Russo Problem 5.10 (Part 1) — Exact Optimal Extension Norm 2k+1 and Scattered Valdivia Compactum Without a Linear Extension Operator from C([0, omega_1])

## 1. Target Problem and Verbatim Primary Statement

- **Catalog ID:** `ARXM-30127`
- **Source:** Petr Hájek and Tommaso Russo, *Norming Markushevich bases: recent results and open problems*, `arXiv:2402.18442v3` (updated 2025-09-30; published in *Papers on Analysis and Functional Analysis*, Yokohama Publishers, 2025).
- **Exact TeX location:** `manuscript.tex`, Section 5 (`\section{Godefroy's problem for $\C(\K)$ spaces}`), lines 658–662, `\label{probl: extension op}` (numbered **Problem 5.10** in the compiled PDF).

### Verbatim TeX Statement (`manuscript.tex`, lines 658–662)

```latex
The second problem is related to the containment of $[0,\omega_1]$ in $\K$.
\begin{problem}\label{probl: extension op} Let $\K$ be a scattered Valdivia compactum that contains $[0,\omega_1]$. Is there a linear extension operator from $\C([0,\omega_1])$ to $\C(\K)$?

More generally, does $\C([0,\omega_1])$ embed into $\C(\K)$?
\end{problem}
```

### Standard Definitions (Verbatim Reference: `manuscript.tex`, lines 271 & 669–675)

- A compact Hausdorff space $K$ is **Valdivia** if there exists a homeomorphic embedding $h : K \to [-1, 1]^\Gamma$ (equivalently into $[0, 1]^\Gamma$ or $\{0, 1\}^\Gamma \subset [-1, 1]^\Gamma$) such that $h^{-1}(\Sigma(\Gamma))$ is dense in $K$, where $\Sigma(\Gamma) := \{x \in [-1, 1]^\Gamma : \{\gamma \in \Gamma : x(\gamma) \neq 0\} \text{ is countable}\}$.
- A topological space $K$ is **scattered** if every non-empty subset (equivalently, every non-empty closed subset) of $K$ contains an isolated point.
- Given a closed copy $L \subset K$ homeomorphic to $[0, \omega_1]$, a **linear extension operator** from $C(L)$ to $C(K)$ is a bounded linear right inverse $T : C(L) \to C(K)$ to the restriction map $R : C(K) \to C(L)$, $Rf := f|_L$ (i.e. $(Tf)|_L = f$ for all $f \in C(L)$).
- Immediately following Problem 5.10 (`manuscript.tex`, lines 669–675, Example 5.11), Hájek and Russo credit Antonio Avilés and Grzegorz Plebanek for showing that the answer is negative if either hypothesis is dropped: $\{0, 1\}^{\omega_1}$ is Valdivia (not scattered) and $\gamma\omega$ (a compactification of $\omega$ with remainder $[0, \omega_1]$) is scattered (not Valdivia), and both are c.c.c., preventing even an embedding $C([0, \omega_1]) \hookrightarrow C(K)$.

### Summary of Resolution

We **completely and unconditionally resolve the first question of Problem 5.10 in ZFC in the negative**, and **strictly separate it from the second question**:

1. **Exact Optimal Extension Norm Hierarchy (Theorem A):** For every integer $k \ge 1$, there exists a scattered Valdivia compactum $K_k \subset \{0, 1\}^{\omega_1}$ containing the canonical closed copy $L := \{\mathbf{1}_{[0, \alpha)} : \alpha \le \omega_1\} \cong [0, \omega_1]$ such that the optimal norm of a linear extension operator from $C(L)$ to $C(K_k)$ is **exactly**
   $$\inf\big\{\|T\| : T \in \mathcal{L}(C(L), C(K_k)),\; (Tf)|_L = f\ \forall f \in C(L)\big\} = 2k + 1.$$
2. **Negative Resolution of Problem 5.10, Part 1 (Theorem B):** The union $K := \bigcup_{k=1}^\infty K_k \subset \{0, 1\}^{\omega_1}$ is a scattered Valdivia compactum containing $L \cong [0, \omega_1]$ that admits **no bounded linear extension operator** $T : C(L) \to C(K)$.
3. **Optimal Topological Invariants (Theorem C):** $K$ (and each $K_k$) has minimal possible Cantor–Bendixson height $\omega_1 + 1$, is 1-point-off-Corson ($K \cap \Sigma(\omega_1) = K \setminus \{\vec{1}\}$), admits a commutative retractional skeleton $\{r_\gamma : \gamma < \omega_1\}$, and possesses a P-point $\vec{1}$.
4. **Sharp Separation from Part 2 (Theorem D):** Despite the non-existence of any linear extension operator from $C(L)$ to $C(K)$, $K$ admits an explicit continuous surjection $q : K \twoheadrightarrow [0, \omega_1]$ with a continuous section $s : [0, \omega_1] \hookrightarrow L \subset K$ ($q \circ s = \mathrm{id}_{[0,\omega_1]}$). Consequently, $C([0, \omega_1])$ embeds **isometrically and $1$-complementedly** into $C(K)$.

*(Transparency note on Part 2: Whether $C([0, \omega_1])$ embeds isomorphically into $C(K)$ for **every** scattered Valdivia compactum $K \supset [0, \omega_1]$—such as the semi-Eberlein space $K_\rho$ of Hájek–Russo–Somaglia–Todorčević, which has no P-points—remains open and is tightly coupled to Problem 4.5 and Godefroy's problem for Valdivia compacta. Theorem D demonstrates that the extension-operator approach of Part 1 fails strictly before Part 2, even in the presence of a P-point and a $1$-complemented isometric copy of $C([0,\omega_1])$.)*

---

## 3. Complete Self-Contained ZFC Proof

Throughout, we write $\mathrm{Lim}(\omega_1) := \{\beta < \omega_1 : \beta > 0 \text{ and } \beta \text{ is a limit ordinal}\}$, which is a closed unbounded (club) subset of $\omega_1$. We endow $\{0, 1\}^{\omega_1}$ with the compact product topology and $[0, \omega_1]$ with the compact order topology. For any $A \subset \omega_1$, $\mathbf{1}_A \in \{0, 1\}^{\omega_1}$ denotes its indicator function; in particular $\vec{1} := \mathbf{1}_{[0, \omega_1)}$ and $\vec{0} := \mathbf{1}_\emptyset$.

### 3.1. Preliminaries: Ulam's Stationary Splitting

**Lemma 1 (Ulam, 1930; self-contained ZFC proof).** *There exists a sequence $(\Lambda_k)_{k=1}^\infty$ of pairwise disjoint stationary subsets of $\omega_1$ such that $\Lambda_k \subset \mathrm{Lim}(\omega_1)$ for every $k \ge 1$.*

*Proof.* For each countable ordinal $\beta < \omega_1$, fix an injection $f_\beta : \beta \hookrightarrow \omega$. For every $\alpha < \omega_1$ and $n < \omega$, define
$$A_{\alpha, n} := \{\beta < \omega_1 : \beta > \alpha \text{ and } f_\beta(\alpha) = n\}.$$
Two combinatorial properties hold immediately:
1. **Row disjointness:** For fixed $n < \omega$ and $\alpha_1 < \alpha_2 < \omega_1$, we have $A_{\alpha_1, n} \cap A_{\alpha_2, n} = \emptyset$, since any $\beta$ in the intersection would satisfy $f_\beta(\alpha_1) = n = f_\beta(\alpha_2)$, contradicting injectivity of $f_\beta$.
2. **Column exhaustion:** For fixed $\alpha < \omega_1$, $\bigcup_{n < \omega} A_{\alpha, n} = (\alpha, \omega_1)$.

For each $\alpha < \omega_1$, the set $\mathrm{Lim}(\omega_1) \cap (\alpha, \omega_1)$ is a club (hence stationary) in $\omega_1$, and equals $\bigcup_{n < \omega} (A_{\alpha, n} \cap \mathrm{Lim}(\omega_1))$. Because $\omega_1$ is regular, a countable union of non-stationary subsets of $\omega_1$ is non-stationary; hence for each $\alpha < \omega_1$ there exists $n(\alpha) < \omega$ such that $A_{\alpha, n(\alpha)} \cap \mathrm{Lim}(\omega_1)$ is stationary. By the pigeonhole principle on $\omega_1 \to \omega$, there exists $n_* < \omega$ such that $I := \{\alpha < \omega_1 : n(\alpha) = n_*\}$ is uncountable. Pick a strictly increasing sequence $\alpha_1 < \alpha_2 < \dots$ in $I$ and set
$$\Lambda_k := A_{\alpha_k, n_*} \cap \mathrm{Lim}(\omega_1) \qquad (k = 1, 2, 3, \dots).$$
Then each $\Lambda_k$ is a stationary subset of $\mathrm{Lim}(\omega_1)$, and by row disjointness for $n = n_*$ the sets $(\Lambda_k)_{k=1}^\infty$ are pairwise disjoint. $\square$

---

### 3.2. Construction of the Spaces $L$, $K_k$, and $K$

Fix pairwise disjoint stationary sets $(\Lambda_k)_{k=1}^\infty$ inside $\mathrm{Lim}(\omega_1)$ from Lemma 1. Inside $\{0, 1\}^{\omega_1}$, define:
$$L := \big\{\mathbf{1}_{[0, \alpha)} : 0 \le \alpha \le \omega_1\big\},$$
$$K_k := \Big\{\mathbf{1}_{[0, \alpha) \cup F} : 0 \le \alpha \le \omega_1,\; F \subset \Lambda_k \cap (\alpha, \omega_1),\; |F| \le k\Big\} \qquad (k \ge 1),$$
$$K := \bigcup_{k=1}^\infty K_k \subset \{0, 1\}^{\omega_1}.$$
(When $\alpha = \omega_1$, the interval $(\omega_1, \omega_1)$ is empty, so $F = \emptyset$ and the unique point with $\alpha = \omega_1$ is $\vec{1} \in L \subset K_k$.)

**Lemma 2 (Homeomorphic copy of $[0, \omega_1]$ and canonical representation).**
1. *The map $\iota : [0, \omega_1] \to L$, $\iota(\alpha) := \mathbf{1}_{[0, \alpha)}$, is a homeomorphism.*
2. *Every point $x \in K$ admits a unique canonical representation $x = \mathbf{1}_{[0, \alpha(x)) \cup F(x)}$ with $0 \le \alpha(x) \le \omega_1$ and $F(x) \subset \Lambda_k \cap (\alpha(x), \omega_1)$ (for some $k \ge 1$) of size $|F(x)| \le k$. Specifically,*
   $$\alpha(x) = \min\{\gamma < \omega_1 : x(\gamma) = 0\} \quad (\text{with } \min\emptyset := \omega_1), \qquad F(x) = \{\gamma \in (\alpha(x), \omega_1) : x(\gamma) = 1\}.$$
   *Whenever $F(x) \neq \emptyset$, the index $k = k(x)$ such that $F(x) \subset \Lambda_k$ is uniquely determined.*
3. *(Boundary-gluing limit) For any $k \ge 1$ and any non-empty $F = \{\beta_1 < \dots < \beta_m\} \subset \Lambda_k$ with $1 \le m \le k$, as $\alpha \uparrow \beta_1$ in $[0, \beta_1)$ we have*
   $$\lim_{\alpha \uparrow \beta_1} \mathbf{1}_{[0, \alpha) \cup F} = \mathbf{1}_{[0, \beta_1 + 1) \cup (F \setminus \{\beta_1\})} \in K_k,$$
   *and the right-hand side is already in canonical form.*

*Proof.* (1) $\iota$ is injective since $\alpha < \beta$ implies $\iota(\alpha)(\alpha) = 0 \neq 1 = \iota(\beta)(\alpha)$. For each $\gamma < \omega_1$, $\{\alpha \le \omega_1 : \iota(\alpha)(\gamma) = 1\} = (\gamma, \omega_1]$ is clopen in $[0, \omega_1]$, so $\iota$ is continuous; since $[0, \omega_1]$ is compact and $\{0, 1\}^{\omega_1}$ is Hausdorff, $\iota$ is a homeomorphism onto $L$.

(2) If $x = \mathbf{1}_{[0, \alpha) \cup F}$ with $F \subset (\alpha, \omega_1)$ (strictly above $\alpha$), then $x(\gamma) = 1$ for all $\gamma < \alpha$, and if $\alpha < \omega_1$ then $x(\alpha) = 0$. Hence $\alpha$ is uniquely recovered as $\min\{\gamma < \omega_1 : x(\gamma) = 0\}$, and $F$ is uniquely recovered as $\{\gamma > \alpha : x(\gamma) = 1\}$. Pairwise disjointness of $(\Lambda_k)_{k=1}^\infty$ makes $k(x)$ unique whenever $F(x) \neq \emptyset$.

(3) Fix $\xi < \omega_1$. If $\xi < \beta_1$, eventually $\xi < \alpha$ so $\mathbf{1}_{[0, \alpha) \cup F}(\xi) = 1$. If $\xi = \beta_1$, then $\beta_1 \in F$ gives value $1$ for all $\alpha < \beta_1$. If $\xi > \beta_1$, then $\xi > \alpha$, so $\mathbf{1}_{[0, \alpha) \cup F}(\xi) = \mathbf{1}_{F \setminus \{\beta_1\}}(\xi)$. Thus the pointwise limit is $\mathbf{1}_{[0, \beta_1] \cup (F \setminus \{\beta_1\})} = \mathbf{1}_{[0, \beta_1 + 1) \cup (F \setminus \{\beta_1\})}$. Since $\beta_1 \in \Lambda_k \subset \mathrm{Lim}(\omega_1)$, $\beta_1 + 1$ is a successor ordinal and therefore $\beta_1 + 1 \notin \Lambda_k$. Every $\beta_r$ ($r \ge 2$) belongs to $\Lambda_k$ and satisfies $\beta_r > \beta_1$, hence $\beta_r > \beta_1 + 1$ strictly. Thus $F \setminus \{\beta_1\} \subset \Lambda_k \cap (\beta_1 + 1, \omega_1)$ with $|F \setminus \{\beta_1\}| = m - 1 \le k$, so the limit is in canonical form in $K_k$. $\square$

---

### 3.3. Topological Properties of $K_k$ and $K$ (Theorem C)

**Theorem C (Compactness, Valdivia, Retractional Skeleton, P-point, Scatteredness, Minimal CB Height).**
*For every $k \ge 1$, both $K_k$ and $K = \bigcup_{k=1}^\infty K_k$ satisfy:*
1. *$K_k$ and $K$ are closed in $\{0, 1\}^{\omega_1}$, hence compact Hausdorff.*
2. *$K \cap \Sigma(\omega_1) = K \setminus \{\vec{1}\}$ is dense in $K$ (and $K_k \cap \Sigma(\omega_1) = K_k \setminus \{\vec{1}\}$ is dense in $K_k$); in particular, $K$ and every $K_k$ are Valdivia compacta (in fact, 1-point-off-Corson).*
3. *The coordinate projections $r_\gamma(x) := x \cdot \mathbf{1}_{[0, \gamma)}$ ($\gamma < \omega_1$) map $K_k$ into $K_k$ and $K$ into $K$, forming a commutative retractional skeleton ($r_\gamma \circ r_\delta = r_{\min(\gamma, \delta)}$, $r_\gamma(K)$ metrizable, $r_\gamma(x) \to x$ as $\gamma \uparrow \omega_1$).*
4. *$\vec{1}$ is a P-point of $K$ (and of every $K_k$).*
5. *$K$ and every $K_k$ are scattered, with exact Cantor–Bendixson height $\omega_1 + 1$ (specifically, $K^{(\omega_1)} = K_k^{(\omega_1)} = \{\vec{1}\}$ and $K^{(\omega_1 + 1)} = \emptyset$).*

*Proof.*
**(1) Compactness.** Let $(x_i)_{i \in I}$ be a net in $K$ converging pointwise to $x \in \{0, 1\}^{\omega_1}$. Write $x_i = \mathbf{1}_{[0, \alpha_i) \cup F_i}$ in canonical form. By compactness of $[0, \omega_1]$, pass to a subnet (still indexed by $i$) such that $\alpha_i \to \tilde{\alpha} \in [0, \omega_1]$ in the order topology.
- For every $\xi < \tilde{\alpha}$, eventually $\alpha_i > \xi$, so $x_i(\xi) = 1$, whence $x(\xi) = 1$. If $\tilde{\alpha} = \omega_1$, then $x = \vec{1} \in L \subset K_k \subset K$.
- Assume now $\tilde{\alpha} < \omega_1$, and define $E := \{\xi \in [\tilde{\alpha}, \omega_1) : x(\xi) = 1\}$, so $x = \mathbf{1}_{[0, \tilde{\alpha}) \cup E}$. Because $[0, \tilde{\alpha}] = [0, \tilde{\alpha} + 1)$ is an open neighborhood of $\tilde{\alpha}$ in $[0, \omega_1]$, we have $\alpha_i \le \tilde{\alpha}$ eventually. Therefore, for every $\xi \ge \tilde{\alpha}$, eventually $\xi \notin [0, \alpha_i)$, so $x_i(\xi) = 1$ holds if and only if $\xi \in F_i$.
- If $E = \emptyset$, then $x = \mathbf{1}_{[0, \tilde{\alpha})} \in L \subset K_k \subset K$.
- If $E \neq \emptyset$, pick $\gamma_0 \in E$. Since $x(\gamma_0) = 1$, eventually $\gamma_0 \in F_i$. By pairwise disjointness of $(\Lambda_k)_{k=1}^\infty$, there is a unique $k_0 \ge 1$ with $\gamma_0 \in \Lambda_{k_0}$, and eventually $F_i \subset \Lambda_{k_0}$ with $|F_i| \le k_0$. Now for any finite subset $G \subset E$, eventually $G \subset F_i \subset \Lambda_{k_0}$, so $G \subset \Lambda_{k_0}$ and $|G| \le k_0$. Hence $E \subset \Lambda_{k_0}$ and $|E| \le k_0$.
- Finally, if $\tilde{\alpha} \notin E$, then $E \subset \Lambda_{k_0} \cap (\tilde{\alpha}, \omega_1)$ and $x = \mathbf{1}_{[0, \tilde{\alpha}) \cup E} \in K_{k_0} \subset K$. If $\tilde{\alpha} \in E$, then $\tilde{\alpha} \in \Lambda_{k_0} \subset \mathrm{Lim}(\omega_1)$, so every $\beta \in E \setminus \{\tilde{\alpha}\}$ satisfies $\beta > \tilde{\alpha} + 1$; thus $x = \mathbf{1}_{[0, \tilde{\alpha} + 1) \cup (E \setminus \{\tilde{\alpha}\})} \in K_{k_0} \subset K$.
If the original net lies in a single $K_k$, then necessarily $k_0 = k$, so $x \in K_k$. Thus $K_k$ and $K$ are closed in $\{0, 1\}^{\omega_1}$.

**(2) Valdivia.** Every $x = \mathbf{1}_{[0, \alpha) \cup F} \in K \setminus \{\vec{1}\}$ has $\alpha < \omega_1$ and $F$ finite, so $\mathrm{supp}(x) = [0, \alpha) \cup F$ is countable; hence $K \cap \Sigma(\omega_1) = K \setminus \{\vec{1}\}$. Because $\mathbf{1}_{[0, \alpha)} \in L \setminus \{\vec{1}\}$ converges to $\vec{1}$ as $\alpha \uparrow \omega_1$, $K \cap \Sigma(\omega_1)$ is dense in $K$ (and likewise for $K_k$). Since $\{0, 1\}^{\omega_1} \subset [-1, 1]^{\omega_1}$, the inclusion witnesses that $K$ and $K_k$ are Valdivia compacta.

**(3) Commutative retractional skeleton.** For $x = \mathbf{1}_{[0, \alpha) \cup F} \in K_k$ and $\gamma < \omega_1$, if $\gamma \le \alpha$ then $r_\gamma(x) = \mathbf{1}_{[0, \gamma)} \in L \subset K_k$, while if $\gamma > \alpha$ then $r_\gamma(x) = \mathbf{1}_{[0, \alpha) \cup (F \cap [0, \gamma))} \in K_k$ since $F \cap [0, \gamma) \subset \Lambda_k \cap (\alpha, \omega_1)$ has size $\le |F| \le k$. Continuity, commutation $r_\gamma \circ r_\delta = r_{\min(\gamma, \delta)}$, metrizability of $r_\gamma(K) \subset \{0, 1\}^\gamma$, and pointwise convergence $r_\gamma(x) \to x$ are immediate.

**(4) P-point.** Given countably many neighborhoods $(U_n)_{n=1}^\infty$ of $\vec{1}$ in $K$, choose finite sets $A_n \subset \omega_1$ such that $\{x \in K : x(\xi) = 1\ \forall \xi \in A_n\} \subset U_n$. Set $\eta := \sup(\bigcup_{n=1}^\infty A_n) < \omega_1$ and $\gamma := \eta + 1$. Because $\gamma$ is a successor ordinal, $\gamma \notin \bigcup_{k=1}^\infty \Lambda_k$, so for any $x \in K$, $x(\gamma) = 1$ implies $\alpha(x) > \gamma$, hence $[0, \eta] \subset [0, \alpha(x))$ and $x \in \bigcap_{n=1}^\infty U_n$. Thus $\{x \in K : x(\gamma) = 1\}$ is a clopen neighborhood of $\vec{1}$ contained in $\bigcap_{n=1}^\infty U_n$.

**(5) Scatteredness and exact Cantor–Bendixson height.** Let $A \subset K$ be any non-empty subset, and set $\alpha_* := \min\{\alpha(x) : x \in A\} \le \omega_1$.
- If $\alpha_* = \omega_1$, then $A = \{\vec{1}\}$, so $\vec{1}$ is isolated in $A$.
- If $\alpha_* < \omega_1$, consider the clopen set $W := \{x \in K : x(\alpha_*) = 0\}$. For $x \in A$, $\alpha(x) \ge \alpha_*$, so $x \in W \iff \alpha(x) = \alpha_*$.
  - If every $x \in A \cap W$ has $F(x) = \emptyset$, then $A \cap W = \{\mathbf{1}_{[0, \alpha_*)}\}$, isolating $\mathbf{1}_{[0, \alpha_*)}$ in $A$.
  - Otherwise, choose $x_0 \in A \cap W$ with $F(x_0) \neq \emptyset$, pick $\gamma_0 \in F(x_0)$, and let $k_0 \ge 1$ be the unique index with $\gamma_0 \in \Lambda_{k_0}$. On the clopen set $V_0 := \{x \in K : x(\alpha_*) = 0 \text{ and } x(\gamma_0) = 1\}$, every $x \in A \cap V_0$ has $\alpha(x) = \alpha_*$ and $\gamma_0 \in F(x)$, forcing $F(x) \subset \Lambda_{k_0}$ and $|F(x)| \le k_0$. Choose $x_* \in A \cap V_0$ maximizing $|F(x)|$, and set
    $$V_* := \big\{x \in K : x(\alpha_*) = 0 \text{ and } x(\gamma) = 1\ \forall \gamma \in F(x_*)\big\}.$$
    Since $\gamma_0 \in F(x_*)$, we have $V_* \subset V_0$. For any $x \in A \cap V_*$, we have $\alpha(x) = \alpha_*$ and $F(x_*) \subset F(x)$, while maximality of $|F(x_*)|$ on $A \cap V_0$ forces $|F(x)| \le |F(x_*)|$, hence $F(x) = F(x_*)$ and $x = x_*$. Thus $A \cap V_* = \{x_*\}$, so $x_*$ is isolated in $A$.

To compute the exact Cantor–Bendixson height, observe first that $L \subset K_k \subset K$ gives $\vec{1} \in L^{(\zeta)} \subset K_k^{(\zeta)} \subset K^{(\zeta)}$ for every $\zeta < \omega_1$, so $\vec{1} \in K_k^{(\omega_1)} \subset K^{(\omega_1)}$. Conversely, fix any $x \in K \setminus \{\vec{1}\}$, choose a successor ordinal $\eta > \alpha(x)$, and consider the clopen neighborhood $U_\eta := \{y \in K : y(\eta) = 0\} = \{y \in K : \alpha(y) \le \eta\}$ (using $\eta \notin \bigcup_k \Lambda_k$). Let $\tau := \mathrm{ht}([0, \eta]) < \omega_1$ be the countable Cantor–Bendixson height of $[0, \eta]$. We claim by induction on $m = 0, 1, \dots, k$ that for every $k \ge 1$, the set $\{y \in U_\eta \cap K_k : |F(y)| \ge k - m\}$ vanishes after at most $(m + 1)\tau$ Cantor–Bendixson derivatives of $U_\eta \cap K_k$. Indeed, inside the closed set $Z_j := \{y \in U_\eta \cap K_k : |F(y)| \le j\}$ (closed by the same net argument as in part (1)), for $j = 0$ we have $Z_0 = L \cap U_\eta \cong [0, \eta]$ so $Z_0^{(\tau)} = \emptyset$, while for $j \ge 1$ each fixed $j$-element set $F \subset \Lambda_k$ defines the subset
$$O_{j, F} := \{y \in Z_j : F(y) = F\} = Z_j \cap \{y : y(\gamma) = 1\ \forall \gamma \in F\} \cap \bigcup_{\xi < \min F} \{y : y(\xi) = 0\},$$
which is open in $Z_j$ (the final union enforces $\alpha(y) < \min F$, so every $\gamma \in F$ lies strictly above $\alpha(y)$ and hence in $F(y)$, forcing $F(y) = F$ since $|F(y)| \le j$) and homeomorphic via $y \mapsto \alpha(y)$ to the open initial segment $[0, \min(\eta + 1, \min F))$ of $[0, \eta]$; hence $O_{j, F}^{(\tau)} = \emptyset$, so $Z_j^{(\tau)} \subset Z_{j-1}$. Inductively, $(U_\eta \cap K_k)^{((k+1)\tau)} = \emptyset$. Now in $U_\eta \subset K$, every point $y \in U_\eta \setminus L$ has a clopen neighborhood $U_\eta \cap \{z : z(\gamma_0) = 1\} \subset U_\eta \cap K_{k_0}$ (for $\gamma_0 \in F(y) \subset \Lambda_{k_0}$), hence is removed before stage $(k_0 + 1)\tau < \omega \cdot \tau$. Therefore $U_\eta^{(\omega \cdot \tau)} \subset L \cap U_\eta \cong [0, \eta]$, and consequently $U_\eta^{(\omega \cdot \tau + \tau)} = \emptyset$. Since $\omega \cdot \tau + \tau < \omega_1$ and $U_\eta$ is open in $K$, we obtain $x \notin K^{(\omega_1)}$. Thus $K^{(\omega_1)} = K_k^{(\omega_1)} = \{\vec{1}\}$ and $K^{(\omega_1 + 1)} = \emptyset$. $\square$

---

### 3.4. Exact Optimal Extension Norm Theorem on $K_k$ (Theorem A)

We identify $C(L)$ isometrically with $C([0, \omega_1])$ via $\iota(\alpha) = \mathbf{1}_{[0, \alpha)}$. Thus a linear extension operator $T : C(L) \to C(K_k)$ corresponds to a bounded linear operator $T : C([0, \omega_1]) \to C(K_k)$ satisfying $(Tf)(\mathbf{1}_{[0, \alpha)}) = f(\alpha)$ for all $f \in C([0, \omega_1])$ and all $\alpha \le \omega_1$.

**Theorem A (Exact Optimal Extension Norm on $K_k$).** *For every integer $k \ge 1$:*
1. *(Upper bound) The linear operator $T_k : C([0, \omega_1]) \to C(K_k)$ given by*
   $$(T_k f)\big(\mathbf{1}_{[0, \alpha) \cup F}\big) := f(\alpha) + \sum_{\beta \in F} \big(f(\beta + 1) - f(\beta)\big) \qquad (\mathbf{1}_{[0, \alpha) \cup F} \in K_k \text{ in canonical form})$$
   *is a well-defined bounded linear extension operator with $\|T_k\| = 2k + 1$.*
2. *(Matching lower bound) Every bounded linear extension operator $T : C([0, \omega_1]) \to C(K_k)$ satisfies $\|T\| \ge 2k + 1$.*

*Proof of Part (1) (Upper bound and exact norm of $T_k$).*
Linearity and the extension property $(T_k f)(\mathbf{1}_{[0, \alpha)}) = f(\alpha)$ are immediate from $F(\mathbf{1}_{[0, \alpha)}) = \emptyset$. For any $x = \mathbf{1}_{[0, \alpha) \cup F} \in K_k$, $|F| \le k$ gives
$$|(T_k f)(x)| \le |f(\alpha)| + \sum_{\beta \in F} (|f(\beta + 1)| + |f(\beta)|) \le (2k + 1)\|f\|_\infty,$$
so $\|T_k\| \le 2k + 1$. To see $\|T_k\| = 2k + 1$, pick $\beta_1 < \beta_2 < \dots < \beta_k$ in $\Lambda_k \subset \mathrm{Lim}(\omega_1)$. Then $0 < \beta_1 < \beta_1 + 1 < \beta_2 < \dots < \beta_k < \beta_k + 1 < \omega_1$, and the $2k + 1$ sets
$$\{0\},\quad (0, \beta_1],\quad \{\beta_1 + 1\},\quad (\beta_1 + 1, \beta_2],\quad \dots,\quad \{\beta_{k-1} + 1\},\quad (\beta_{k-1} + 1, \beta_k],\quad [\beta_k + 1, \omega_1]$$
form a clopen partition of $[0, \omega_1]$ (since every $\beta_r$ is a limit ordinal and every $\beta_r + 1$ is a successor ordinal). Define $f_* \in C([0, \omega_1])$ to take value $+1$ on $\{0\}$, $\{\beta_r + 1\}$ ($1 \le r \le k - 1$), and $[\beta_k + 1, \omega_1]$, and value $-1$ on $(0, \beta_1]$ and $(\beta_r + 1, \beta_{r+1}]$ ($1 \le r \le k - 1$). Then $\|f_*\|_\infty = 1$, and at $x_* := \mathbf{1}_{\{\beta_1, \dots, \beta_k\}} \in K_k$ (with $\alpha(x_*) = 0$) we obtain
$$(T_k f_*)(x_*) = f_*(0) + \sum_{r=1}^k \big(f_*(\beta_r + 1) - f_*(\beta_r)\big) = 1 + \sum_{r=1}^k (1 - (-1)) = 2k + 1.$$

It remains to verify continuity of $T_k f$ on $K_k$ for fixed $f \in C([0, \omega_1])$. Let $(x_i)_{i \in I}$ be a net in $K_k$ converging to $x \in K_k$. Since $T_k f$ is bounded, it suffices to show that every subnet of $(x_i)$ admits a further subnet along which $(T_k f)(x_i) \to (T_k f)(x)$. Write $x_i = \mathbf{1}_{[0, \alpha_i) \cup F_i}$ in canonical form. Passing to a subnet, we may assume:
- $\alpha_i \to \tilde{\alpha} \in [0, \omega_1]$ in $[0, \omega_1]$;
- $|F_i| = m$ is constant ($0 \le m \le k$), and writing $F_i = \{\beta_{i, 1} < \dots < \beta_{i, m}\}$, for each $r \in \{1, \dots, m\}$ the net $(\beta_{i, r})$ converges to some $\gamma_r \in [0, \omega_1]$;
- for each $r \in \{1, \dots, m\}$, either (Case i) $\beta_{i, r} = \gamma_r$ eventually, or (Case ii) $\beta_{i, r} \neq \gamma_r$ for all $i$.

Observe the behavior of each index $r \in \{1, \dots, m\}$:
- In **Case (i)**, $\beta_{i, r} > \alpha_i$ forces $\gamma_r \ge \tilde{\alpha}$, and $\gamma_r \in \Lambda_k$ is fixed with $f(\beta_{i, r} + 1) - f(\beta_{i, r}) = f(\gamma_r + 1) - f(\gamma_r)$ eventually. Moreover, distinct Case-(i) indices $r < s$ satisfy $\gamma_r < \gamma_s$ since $\beta_{i, r} < \beta_{i, s}$.
- In **Case (ii)**, since $\beta_{i, r} \to \gamma_r$ in $[0, \omega_1]$ with $\beta_{i, r} \neq \gamma_r$ and $[0, \gamma_r]$ is open when $\gamma_r < \omega_1$, we have $\beta_{i, r} < \gamma_r$ eventually and $\gamma_r$ is a limit ordinal (or $\omega_1$). Hence $\beta_{i, r} < \beta_{i, r} + 1 < \gamma_r$ eventually, so both $\beta_{i, r} \to \gamma_r$ and $\beta_{i, r} + 1 \to \gamma_r$. By continuity of $f$ at $\gamma_r$,
  $$f(\beta_{i, r} + 1) - f(\beta_{i, r}) \longrightarrow f(\gamma_r) - f(\gamma_r) = 0.$$
  Moreover, for any fixed $\xi < \omega_1$, eventually $\beta_{i, r} \neq \xi$ (if $\xi < \gamma_r$, eventually $\beta_{i, r} > \xi$; if $\xi \ge \gamma_r$, eventually $\beta_{i, r} < \gamma_r \le \xi$).

Let $E \subset [\tilde{\alpha}, \omega_1) \cap \Lambda_k$ be the set of values $\gamma_r$ from Case (i). If $\tilde{\alpha} = \omega_1$, then no index can be in Case (i) (since $\beta_{i, r} < \omega_1$ would force $\gamma_r = \omega_1 \notin \Lambda_k$, which is Case (ii)), so $x = \vec{1}$ and $(T_k f)(x_i) \to f(\omega_1) + 0 = (T_k f)(\vec{1})$. If $\tilde{\alpha} < \omega_1$, then as in the proof of Theorem C(1), $\alpha_i \le \tilde{\alpha}$ eventually, and since Case-(ii) coordinates eventually avoid every fixed $\xi < \omega_1$, we obtain $x = \mathbf{1}_{[0, \tilde{\alpha}) \cup E}$. Along the subnet,
$$\lim_i (T_k f)(x_i) = f(\tilde{\alpha}) + \sum_{\gamma \in E} \big(f(\gamma + 1) - f(\gamma)\big).$$
- If $\tilde{\alpha} \notin E$, then $x = \mathbf{1}_{[0, \tilde{\alpha}) \cup E}$ is in canonical form, so the limit equals $(T_k f)(x)$.
- If $\tilde{\alpha} \in E$, then $x = \mathbf{1}_{[0, \tilde{\alpha} + 1) \cup (E \setminus \{\tilde{\alpha}\})}$ is in canonical form (as in Lemma 2(3)), and telescoping gives
  $$f(\tilde{\alpha}) + \sum_{\gamma \in E} \big(f(\gamma + 1) - f(\gamma)\big) = f(\tilde{\alpha}) + \big(f(\tilde{\alpha} + 1) - f(\tilde{\alpha})\big) + \sum_{\gamma \in E \setminus \{\tilde{\alpha}\}} \big(f(\gamma + 1) - f(\gamma)\big) = (T_k f)(x).$$
Thus $T_k f \in C(K_k)$. $\square$

---

*Proof of Part (2) (Matching lower bound $\|T\| \ge 2k + 1$ via $k$-step Fodor pressing-down).*
Let $T : C([0, \omega_1]) \to C(K_k)$ be any bounded linear extension operator. To avoid invoking Riesz representation, define for each $x \in K_k$ and each clopen subset $B \subset [0, \omega_1]$ the scalar
$$\mu_x(B) := \big(T(\mathbf{1}_B)\big)(x).$$
Then:
- For every fixed clopen $B \subset [0, \omega_1]$, $x \mapsto \mu_x(B)$ is continuous on $K_k$, and $\mu_{\mathbf{1}_{[0, \alpha)}}(B) = \mathbf{1}_B(\alpha)$ for all $\alpha \le \omega_1$.
- For every $x \in K_k$, $\mu_x$ is finitely additive on clopen subsets of $[0, \omega_1]$.
- For any finite pairwise disjoint collection of clopen sets $B_1, \dots, B_M \subset [0, \omega_1]$ and any $x \in K_k$, letting $\sigma_j \in \{-1, +1\}$ satisfy $\sigma_j \mu_x(B_j) = |\mu_x(B_j)|$ and setting $f := \sum_{j=1}^M \sigma_j \mathbf{1}_{B_j} \in C([0, \omega_1])$, we have $\|f\|_\infty \le 1$ and hence
  $$\sum_{j=1}^M |\mu_x(B_j)| = (Tf)(x) \le \|T\|. \tag{$\star$}$$
Notice that for every successor ordinal $\xi < \omega_1$, both $\{\xi\}$ and $(\xi, \omega_1] = [\xi + 1, \omega_1]$ are clopen in $[0, \omega_1]$; similarly, for any $\xi < \beta < \omega_1$ with $\xi$ successor, $(\xi, \beta] = [\xi + 1, \beta]$ is clopen in $[0, \omega_1]$.

Fix an arbitrary $\varepsilon \in (0, 1/4)$. We prove by induction on $j \in \{1, \dots, k\}$ the following statement:

**Claim $(P_j)$.** *There exist an ordinal $\eta_j < \omega_1$, a stationary subset $S_j \subset \Lambda_k \cap (\eta_j, \omega_1)$, and for each $\beta \in S_j$ a $j$-element set $F_j(\beta) = \{\beta_1 < \beta_2 < \dots < \beta_j\} \subset \Lambda_k$ with $\beta_1 = \beta$, such that for every $\beta \in S_j$ and every $\alpha \in [\eta_j, \beta)$, the point $x = \mathbf{1}_{[0, \alpha) \cup F_j(\beta)} \in K_k$ satisfies:*
1. $\mu_x(\{\beta_r + 1\}) > 1 - \varepsilon$ *for every $r \in \{1, \dots, j\}$;*
2. $|\mu_x((\beta_r + 1, \omega_1])| < \varepsilon$ *for every $r \in \{1, \dots, j - 1\}$.*

**Base case ($j = 1$).** Fix any $\beta \in \Lambda_k \subset \mathrm{Lim}(\omega_1)$. By Lemma 2(3), $\mathbf{1}_{[0, \alpha) \cup \{\beta\}} \to \mathbf{1}_{[0, \beta + 1)}$ in $K_k$ as $\alpha \uparrow \beta$. Since $x \mapsto \mu_x(\{\beta + 1\})$ is continuous on $K_k$ and equals $1$ at $\mathbf{1}_{[0, \beta + 1)}$, there exists $h(\beta) < \beta$ such that for all $\alpha \in [h(\beta), \beta)$,
$$\mu_{\mathbf{1}_{[0, \alpha) \cup \{\beta\}}}(\{\beta + 1\}) > 1 - \varepsilon.$$
Since $h : \Lambda_k \to \omega_1$ is regressive ($h(\beta) < \beta$ for all $\beta \in \Lambda_k$, as $0 \notin \mathrm{Lim}(\omega_1)$) and $\Lambda_k$ is stationary, **Fodor's Pressing-Down Lemma** yields $\eta_1 < \omega_1$ and a stationary set $S_1 \subset \Lambda_k$ such that $h(\beta) = \eta_1$ for all $\beta \in S_1$. Automatically $\beta > h(\beta) = \eta_1$ for all $\beta \in S_1$, so $S_1 \subset \Lambda_k \cap (\eta_1, \omega_1)$. Setting $F_1(\beta) := \{\beta\}$ establishes $(P_1)$ (condition (2) is vacuous for $j = 1$).

**Inductive step ($(P_j) \implies (P_{j+1})$ for $1 \le j \le k - 1$).** Assume $(P_j)$ holds with data $\eta_j$, $S_j$, and $F_j(\cdot)$.

Fix any $\beta \in \Lambda_k \cap (\eta_j, \omega_1)$. Because $S_j$ is stationary (hence unbounded in $\omega_1$) and each $F_j(\gamma)$ is finite, we can inductively choose a sequence $\gamma^{(1)} < \gamma^{(2)} < \dots$ in $S_j$ such that $\gamma^{(1)} > \beta + 1$ and $\gamma^{(n+1)} > \max F_j(\gamma^{(n)})$ for all $n \ge 1$. Then the finite sets $(F_j(\gamma^{(n)}))_{n=1}^\infty$ are pairwise disjoint and lie strictly above $\beta + 1$. Consider the sequence
$$y_n := \mathbf{1}_{[0, \beta + 1) \cup F_j(\gamma^{(n)})} \in K_k \qquad (n \ge 1).$$
For every $\xi < \beta + 1$ we have $y_n(\xi) = 1$, while for every $\xi \ge \beta + 1$ pairwise disjointness of $(F_j(\gamma^{(n)}))_{n=1}^\infty$ implies $y_n(\xi) = 0$ for all but at most one $n$. Hence $y_n \to \mathbf{1}_{[0, \beta + 1)}$ in $K_k$. Since $\mu_{\mathbf{1}_{[0, \beta + 1)}}(\{\beta + 1\}) = 1$ and $\mu_{\mathbf{1}_{[0, \beta + 1)}}((\beta + 1, \omega_1]) = 0$, continuity of these two clopen evaluations provides an index $n_*$ such that $y := y_{n_*}$ satisfies
$$\mu_y(\{\beta + 1\}) > 1 - \varepsilon \qquad \text{and} \qquad |\mu_y((\beta + 1, \omega_1])| < \varepsilon.$$
Let $\gamma(\beta) := \gamma^{(n_*)} \in S_j$, write $F_j(\gamma(\beta)) = \{\gamma_1 < \dots < \gamma_j\}$ (with $\gamma_1 = \gamma(\beta) > \beta + 1$), and set
$$\widetilde{F}(\beta) := \{\beta\} \cup F_j(\gamma(\beta)) = \{\beta_1 < \beta_2 < \dots < \beta_{j+1}\} \subset \Lambda_k,$$
where $\beta_1 := \beta$ and $\beta_{r+1} := \gamma_r$ for $1 \le r \le j$. Notice $|\widetilde{F}(\beta)| = j + 1 \le k$. Furthermore, since $\eta_j < \beta < \beta + 1 < \gamma(\beta)$, we have $\beta + 1 \in [\eta_j, \gamma(\beta))$, so $(P_j)$ applies directly to $y = \mathbf{1}_{[0, \beta + 1) \cup F_j(\gamma(\beta))}$. Combining this with the two inequalities just obtained at $\beta + 1$, the point $y$ satisfies all $2j + 1$ strict inequalities:
$$\mu_y(\{\beta_r + 1\}) > 1 - \varepsilon \;\; (1 \le r \le j + 1), \qquad |\mu_y((\beta_r + 1, \omega_1])| < \varepsilon \;\; (1 \le r \le j).$$

Now let $\alpha \uparrow \beta$. By Lemma 2(3), $\mathbf{1}_{[0, \alpha) \cup \widetilde{F}(\beta)} \to \mathbf{1}_{[0, \beta + 1) \cup F_j(\gamma(\beta))} = y$ in $K_k$. Since all $2j + 1$ inequalities above are strict open conditions on continuous functions of $x \in K_k$, there exists $h(\beta) < \beta$ such that every $x = \mathbf{1}_{[0, \alpha) \cup \widetilde{F}(\beta)}$ with $\alpha \in [h(\beta), \beta)$ satisfies all $2j + 1$ inequalities. Because $\Lambda_k \cap (\eta_j, \omega_1)$ is stationary (intersection of a stationary set with a club) and $h$ is regressive on $\Lambda_k \cap (\eta_j, \omega_1)$, Fodor's Pressing-Down Lemma yields $\eta_{j+1} < \omega_1$ and a stationary subset $S_{j+1} \subset \Lambda_k \cap (\eta_j, \omega_1)$ on which $h(\beta) = \eta_{j+1}$ is constant. Automatically $S_{j+1} \subset \Lambda_k \cap (\eta_{j+1}, \omega_1)$, and setting $F_{j+1}(\beta) := \widetilde{F}(\beta)$ completes the induction.

**Deduction of $\|T\| \ge 2k + 1$ from $(P_k)$.** Apply $(P_k)$ to obtain $\eta_k < \omega_1$, stationary $S_k \subset \Lambda_k \cap (\eta_k, \omega_1)$, and $F_k(\gamma)$ for $\gamma \in S_k$. Define the successor ordinal $\alpha_* := \eta_k + 1$. Just as in the inductive step, pick a sequence $\gamma^{(1)} < \gamma^{(2)} < \dots$ in $S_k \cap (\alpha_*, \omega_1)$ with $\gamma^{(n+1)} > \max F_k(\gamma^{(n)})$, so that $(F_k(\gamma^{(n)}))_{n=1}^\infty$ are pairwise disjoint and lie strictly above $\alpha_*$. Then
$$z_n := \mathbf{1}_{[0, \alpha_*) \cup F_k(\gamma^{(n)})} \in K_k \longrightarrow \mathbf{1}_{[0, \alpha_*)} \in L \qquad (n \to \infty).$$
Because $\alpha_*$ is a successor ordinal, $\{\alpha_*\}$ and $(\alpha_*, \omega_1]$ are clopen in $[0, \omega_1]$, with $\mu_{\mathbf{1}_{[0, \alpha_*)}}(\{\alpha_*\}) = 1$ and $\mu_{\mathbf{1}_{[0, \alpha_*)}}((\alpha_*, \omega_1]) = 0$. Choosing $n$ sufficiently large and writing $z := z_n$ and $F_k(\gamma^{(n)}) = \{\beta_1 < \dots < \beta_k\}$, we have $\eta_k < \alpha_* < \beta_1$, so $\alpha_* \in [\eta_k, \gamma^{(n)})$ and hence both $(P_k)$ and the limit inequalities at $\alpha_*$ hold simultaneously for $z$:
$$\begin{aligned}
\text{(a)}\quad & \mu_z(\{\alpha_*\}) > 1 - \varepsilon, & \text{(b)}\quad & |\mu_z((\alpha_*, \omega_1])| < \varepsilon, \\
\text{(c)}\quad & \mu_z(\{\beta_r + 1\}) > 1 - \varepsilon \;\; (1 \le r \le k), & \text{(d)}\quad & |\mu_z((\beta_r + 1, \omega_1])| < \varepsilon \;\; (1 \le r \le k - 1).
\end{aligned}$$
Set $\beta_0 + 1 := \alpha_*$ for convenience. Since $\beta_1 \in \Lambda_k \subset \mathrm{Lim}(\omega_1)$ and $\alpha_* < \beta_1$, we have $\alpha_* + 1 < \beta_1 < \beta_1 + 1 < \beta_2 < \dots < \beta_k < \beta_k + 1 < \omega_1$. Define the following $2k + 1$ subsets of $[\alpha_*, \omega_1]$:
$$B_0 := \{\alpha_*\}, \qquad B_r := \{\beta_r + 1\} \;\; (1 \le r \le k),$$
$$A_r := (\beta_{r-1} + 1, \beta_r] \;\; (1 \le r \le k - 1), \qquad A_k := (\beta_{k-1} + 1, \omega_1] \setminus \{\beta_k + 1\}.$$
All $2k + 1$ sets are clopen in $[0, \omega_1]$ and pairwise disjoint (their union is $[\alpha_*, \omega_1]$). We estimate $|\mu_z(\cdot)|$ on each set:
- By (a) and (c), $|\mu_z(B_0)| > 1 - \varepsilon$ and $|\mu_z(B_r)| > 1 - \varepsilon$ for $1 \le r \le k$.
- For each $1 \le r \le k - 1$, we have the disjoint clopen decomposition
  $$(\beta_{r-1} + 1, \omega_1] = A_r \;\sqcup\; \{\beta_r + 1\} \;\sqcup\; (\beta_r + 1, \omega_1].$$
  By finite additivity of $\mu_z$ and (b)–(d),
  $$|\mu_z(A_r)| \ge \mu_z(\{\beta_r + 1\}) - |\mu_z((\beta_{r-1} + 1, \omega_1])| - |\mu_z((\beta_r + 1, \omega_1])| > (1 - \varepsilon) - \varepsilon - \varepsilon = 1 - 3\varepsilon.$$
- For $A_k$, the disjoint clopen decomposition $(\beta_{k-1} + 1, \omega_1] = A_k \sqcup \{\beta_k + 1\}$ together with (b)–(d) gives
  $$|\mu_z(A_k)| \ge \mu_z(\{\beta_k + 1\}) - |\mu_z((\beta_{k-1} + 1, \omega_1])| > (1 - \varepsilon) - \varepsilon = 1 - 2\varepsilon.$$

Applying $(\star)$ to these $2k + 1$ pairwise disjoint clopen sets yields
$$\|T\| \ge |\mu_z(B_0)| + \sum_{r=1}^k |\mu_z(B_r)| + \sum_{r=1}^{k-1} |\mu_z(A_r)| + |\mu_z(A_k)| > (k + 1)(1 - \varepsilon) + (k - 1)(1 - 3\varepsilon) + (1 - 2\varepsilon) = 2k + 1 - 4k\varepsilon.$$
Since $\varepsilon \in (0, 1/4)$ was arbitrary, letting $\varepsilon \to 0^+$ yields $\|T\| \ge 2k + 1$. $\square$

---

### 3.5. Disproof of Problem 5.10, Part 1 (Theorem B)

**Theorem B (Negative Resolution of Problem 5.10, Part 1).** *The space $K = \bigcup_{k=1}^\infty K_k$ is a scattered Valdivia compactum containing the closed copy $L \cong [0, \omega_1]$, yet there exists **no** bounded linear extension operator $T : C(L) \to C(K)$.*

*Proof.* By Lemma 2(1) and Theorem C, $K$ is a scattered Valdivia compactum containing $L \cong [0, \omega_1]$. Suppose for contradiction that $T : C(L) \to C(K)$ is a bounded linear extension operator. For every integer $k \ge 1$, the restriction $T^{(k)} f := (Tf)|_{K_k}$ defines a bounded linear extension operator $T^{(k)} : C(L) \to C(K_k)$ with $\|T^{(k)}\| \le \|T\|$. By Theorem A(2), $\|T\| \ge \|T^{(k)}\| \ge 2k + 1$ for all $k \ge 1$, which is impossible. $\square$

---

### 3.6. Sharp Structural Separation from Part 2 (Theorem D)

**Theorem D ($1$-Complemented Isometric Embedding $C([0, \omega_1]) \hookrightarrow C(K)$).** *There exist continuous maps $q : K \twoheadrightarrow [0, \omega_1]$ and $s : [0, \omega_1] \hookrightarrow L \subset K$ such that $q \circ s = \mathrm{id}_{[0, \omega_1]}$. Consequently:*
1. *$J : C([0, \omega_1]) \to C(K)$, $(Jf)(x) := f(q(x))$, is a linear isometry.*
2. *$P : C(K) \to C([0, \omega_1])$, $(Pg)(\gamma) := g(s(\gamma))$, satisfies $\|P\| = 1$ and $P \circ J = \mathrm{id}_{C([0, \omega_1])}$; hence $J \circ P$ is a norm-$1$ linear projection onto $J(C([0, \omega_1]))$.*
3. *In particular, $C([0, \omega_1])$ embeds isometrically and $1$-complementedly into $C(K)$ (and $s \circ q : K \to s([0, \omega_1])$ is a continuous retraction onto a closed subcopy $s([0, \omega_1]) \subset L \subset K$ homeomorphic to $[0, \omega_1]$), even though $L \subset K$ admits no linear extension operator $C(L) \to C(K)$.*

*Proof.* Every ordinal $\alpha < \omega_1$ admits a unique representation $\alpha = \lambda + n$ with $\lambda \in \{0\} \cup \mathrm{Lim}(\omega_1)$ and $n < \omega$. Define $\pi, \sigma : [0, \omega_1] \to [0, \omega_1]$ by $\pi(\omega_1) := \omega_1$, $\sigma(\omega_1) := \omega_1$, and for $\alpha = \lambda + n < \omega_1$:
$$\pi(\lambda + n) := \begin{cases} n & \text{if } \lambda = 0, \\ \lambda & \text{if } \lambda \in \mathrm{Lim}(\omega_1) \text{ and } n \in \{0, 1\}, \\ \lambda + (n - 1) & \text{if } \lambda \in \mathrm{Lim}(\omega_1) \text{ and } n \ge 2, \end{cases} \qquad \sigma(\lambda + n) := \begin{cases} n & \text{if } \lambda = 0, \\ \lambda & \text{if } \lambda \in \mathrm{Lim}(\omega_1) \text{ and } n = 0, \\ \lambda + (n + 1) & \text{if } \lambda \in \mathrm{Lim}(\omega_1) \text{ and } n \ge 1. \end{cases}$$

We verify four properties directly:
1. **$\pi$ is continuous and satisfies $\pi(\beta) = \pi(\beta + 1)$ for all $\beta \in \mathrm{Lim}(\omega_1)$:** On $[0, \omega)$, $\pi$ is the identity; on each block $[\lambda, \lambda + \omega)$ ($\lambda \in \mathrm{Lim}(\omega_1)$), $\pi$ maps $\lambda, \lambda + 1 \mapsto \lambda$ and $\lambda + n \mapsto \lambda + (n - 1)$ ($n \ge 2$), which is weakly increasing and onto $[\lambda, \lambda + \omega)$. Thus $\pi$ is a weakly increasing surjection $[0, \omega_1] \twoheadrightarrow [0, \omega_1]$, hence continuous in the order topology (preimages of basic open intervals $[0, \gamma)$ and $(\gamma, \omega_1]$ are open rays).
2. **$\sigma$ is continuous and satisfies $\pi \circ \sigma = \mathrm{id}_{[0, \omega_1]}$:** Direct evaluation gives $\pi(\sigma(n)) = n$, $\pi(\sigma(\lambda)) = \pi(\lambda) = \lambda$, $\pi(\sigma(\lambda + n)) = \pi(\lambda + n + 1) = \lambda + n$ ($n \ge 1$), and $\pi(\sigma(\omega_1)) = \omega_1$. Furthermore, $\sigma$ is strictly increasing, fixes every limit ordinal $\lambda \in \mathrm{Lim}(\omega_1) \cup \{\omega_1\}$, and satisfies $\gamma \le \sigma(\gamma) < \lambda$ for all $\gamma < \lambda$ (since $\gamma = \mu + n < \lambda$ implies $\mu + n + 1 < \lambda$). Thus $\sigma(\gamma) \uparrow \lambda = \sigma(\lambda)$ as $\gamma \uparrow \lambda$, proving continuity at all limit ordinals (and isolated points are automatic).
3. **$q(x) := \pi(\alpha(x))$ is continuous $K \to [0, \omega_1]$:** Let $(x_i)$ be a net in $K$ converging to $x \in K$. As in Theorem C(1), pass to any subnet such that $\alpha(x_i) \to \tilde{\alpha} \in [0, \omega_1]$; then either $\alpha(x) = \tilde{\alpha}$, or $\tilde{\alpha} \in \Lambda_{k_0} \subset \mathrm{Lim}(\omega_1)$ and $\alpha(x) = \tilde{\alpha} + 1$. In both cases $\pi(\tilde{\alpha}) = \pi(\alpha(x))$, so $q(x_i) = \pi(\alpha(x_i)) \to \pi(\tilde{\alpha}) = \pi(\alpha(x)) = q(x)$. Because $[0, \omega_1]$ is compact and every convergent subnet of $(q(x_i))$ converges to $q(x)$, $q$ is continuous.
4. **Section and $1$-complemented isometric embedding:** Set $s(\gamma) := \mathbf{1}_{[0, \sigma(\gamma))} \in L \subset K$. Then $s = \iota \circ \sigma$ is continuous and $q(s(\gamma)) = \pi(\sigma(\gamma)) = \gamma$. Surjectivity of $q$ yields $\|Jf\|_\infty = \|f\|_\infty$, while $\|Pg\|_\infty \le \|g\|_\infty$ and $(P(Jf))(\gamma) = f(q(s(\gamma))) = f(\gamma)$ give $P \circ J = \mathrm{id}_{C([0, \omega_1])}$ and $\|P\| = 1$. $\square$

---

## 4. Lean 4 + Mathlib4 Formalization Blueprint

Because our proof eliminates Riesz representation and dual weak*-measure machinery in favor of direct clopen indicator evaluations $\mu_x(B) := (T(\mathbf{1}_B))(x)$, every single ingredient maps cleanly onto existing Mathlib4 libraries:

### Suggested Module Architecture

1. **`UlamSplitting.lean`** (Lemma 1):
   - Use `Ordinal` (`Mathlib.SetTheory.Ordinal.Arithmetic`), `Cardinal.aleph 1`, `Ordinal.isLimit`, and `Set.Club` / `Set.Stationary` (or define `IsClub` and `IsStationary` directly on `{α : Ordinal // α < ω₁}`).
   - Construct injections `f β : {α // α < β} ↪ ℕ` via `Cardinal.mk_lt_aleph1` / `Countable.exists_injective_nat`.
   - Prove countable union of non-stationary sets is non-stationary (`Ordinal.cof_omega1` / `Order.isRegular_aleph_one`) and deduce existence of `Λ : ℕ → Set {α : Ordinal // α < ω₁}` pairwise disjoint, stationary, inside `Lim(ω₁)`.
2. **`SpacesKk.lean`** (Lemma 2 & Theorem C):
   - Ambient space: `Ω := {α : Ordinal // α < ω₁} → Bool` with product topology (`Pi.topologicalSpace`, `CompactSpace Ω` by Tychonoff).
   - Define `L`, `K_k k`, `K := ⋃ k, K_k` as `Set Ω`.
   - Canonical decoding `alphaOf : K → Set.Iic ω₁` via `WellFounded.min` and `FOf : K → Finset {α // α < ω₁}`.
   - Compactness (`IsClosed (K_k k)`, `IsClosed K`): filter/net argument via `Ultrafilter.tendsto` using compactness of `Set.Iic ω₁` and openness of `Set.Iic α` (`OrderTopology`).
   - Valdivia: `Dense {x : K | (Function.support (fun γ => (x.1 γ : ℝ))).Countable}` via `Filter.Tendsto` of `L`.
   - Scatteredness: `∀ A : Set K, A.Nonempty → ∃ x ∈ A, IsOpen ({x} : Set A)` directly implementing the `min α_*` + maximal `|F|` clopen witness.
3. **`OptimalNormUpper.lean`** (Theorem A, Part 1):
   - `C([0, ω₁], ℝ)` as `ContinuousMap (Set.Iic ω₁) ℝ` (`Mathlib.Topology.ContinuousMap.Bounded`).
   - Define `T_k : C(Set.Iic ω₁, ℝ) →L[ℝ] C(K_k k, ℝ)` with formula `f (alphaOf x) + ∑ β ∈ FOf x, (f (β + 1) - f β)`.
   - Prove continuity via ultrafilter convergence (`isClosed_iff_ultrafilter` / `continuous_iff_ultrafilter`), handling Case (i) (`EventuallyEq`) and Case (ii) (`Tendsto` to limit ordinal) with the algebraic telescoping lemma.
   - Prove `‖T_k‖ = 2 * k + 1` using the explicit piecewise-clopen `±1` function `f_star`.
4. **`OptimalNormLower.lean`** (Theorem A, Part 2 & Theorem B):
   - Formalize Fodor's Pressing-Down Lemma on `{α : Ordinal // α < ω₁}` (~40 lines via diagonal intersection of clubs).
   - Define `mu x B := (T (ContinuousMap.indicator_clopen B)) x` for `B : Clopens (Set.Iic ω₁)`.
   - Prove `norm_ge_sum_abs_clopen` (`★`) directly from `‖T‖` applied to `∑ j, sign (mu x (B j)) • indicator (B j)`.
   - Prove `ClaimP j` by `Nat.rec` on `j : Fin k`, then deduce `‖T‖ ≥ 2 * k + 1 - 4 * k * ε` for all `ε > 0`, hence `2 * k + 1 ≤ ‖T‖`, and immediately `IsEmpty (LinearExtensionOp L K)` (Theorem B).
5. **`QuotientRetraction.lean`** (Theorem D):
   - Define `pi_ord` and `sigma_ord` via `Ordinal.limitRecOn` / decomposition `α = λ + n`.
   - Prove `Continuous pi_ord`, `Continuous sigma_ord`, `pi_ord ∘ sigma_ord = id`, and `Continuous (fun x : K => pi_ord (alphaOf x))`.
   - Package `J : C(Set.Iic ω₁, ℝ) →L[ℝ] C(K, ℝ)` and `P : C(K, ℝ) →L[ℝ] C(Set.Iic ω₁, ℝ)` with `Isometry J`, `‖P‖ = 1`, and `P.comp J = ContinuousLinearMap.id ℝ _`.

---

## 5. Computational & Symbolic Verification Summary (`verify.py`)

The standalone Python 3 stdlib-only verifier (`verify.py`, passing `python -O -W error` with exit code `0`) checks:
1. **Ulam Matrix Identities:** Exhaustive verification of row disjointness and column exhaustion across finite matrix sizes $m \in \{6, 12, 20\}$.
2. **Finite Ordinal Models of $K_k$ and $K$ ($k = 1, 2, 3$):** Exact uniqueness of canonical decoding $(\alpha(x), F(x), k(x))$, closure under all boundary gluings $\alpha \to \min F$, closure and commutation of the retractional skeleton $r_\gamma(x) = x \cdot \mathbf{1}_{[0, \gamma)}$, and execution of the constructive scatteredness isolation algorithm on diverse subsets.
3. **Exact Operator $T_k$ Arithmetic ($k = 1, \dots, 5$):** Exact `Fraction` verification of the extension property on $L$, boundary-gluing telescoping identities for every non-trivial leaf, induced operator norm $\max_x \|\mu_x\|_1 = 2k + 1$, and exact attainment $(T_k f_*)(x_*) = 2k + 1$ by the piecewise-clopen $\pm 1$ witness $f_*$.
4. **Exact $(2k+1)$-Partition and Lower-Bound Inequality ($k = 1, \dots, 6$):** Disjointness, exact union $[\alpha_*, \omega_1]$, tail-decomposition additivity identities, and exact `Fraction` verification of $\|\mu\|_1 > 2k + 1 - 4k\varepsilon$ across all $2^k$ tail-sign configurations and $\varepsilon \in \{1/20, 1/100, 1/1000\}$.
5. **Explicit Quotient-Section Pair $(\pi, \sigma)$:** Exhaustive monotonicity, limit-gluing $\pi(\lambda) = \pi(\lambda + 1)$, strict monotonicity and limit continuity of $\sigma$, and exact section identity $\pi \circ \sigma = \mathrm{id}$.

---


## Method, Formal Verification, Limitations, and Reproduction

- **Method and formal proof (`Solution.lean`):** Machine-checked Lean 4 / Mathlib formalization (`artifacts/s66lem-hajek-russo-5-10-valdivia-extension-operator/Solution.lean`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).
- **Scope and limitations:** Every formalized theorem in `Solution.lean` is checked without `sorry`, `admit`, or custom axioms; any surrounding context or numerical checks are documented above and in `verify.py`.
- **Reproduction:** Run `python tools/lean_check.py submissions/solutions/ARXM-30127/artifacts/s66lem-hajek-russo-5-10-valdivia-extension-operator/Solution.lean` (and `python -O -W error submissions/solutions/ARXM-30127/artifacts/s66lem-hajek-russo-5-10-valdivia-extension-operator/verify.py`).

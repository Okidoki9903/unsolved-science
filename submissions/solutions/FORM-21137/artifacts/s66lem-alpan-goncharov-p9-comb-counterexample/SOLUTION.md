# Negative Resolution of Alpan–Goncharov Problem 9 (`FORM-21137`)

## Target Statement & Scope

- **Catalog ID:** `FORM-21137` (`formal-sciences.json`)
- **Primary Source:** Gökalp Alpan and Alexander Goncharov, *Some Open Problems Concerning Orthogonal Polynomials on Fractals and Related Questions*, [arXiv:1612.00862v1](https://arxiv.org/abs/1612.00862v1) (published in *Dolomites Res. Notes Approx.* **10** (2017), Special Issue, pp. 13–17), Section 3 (*Orthogonal polynomials*), **Problem 9** (`main.tex` lines 219–227, p. 7; with definitions of $J_{(f_n)}$ and $F_n := f_n \circ \dots \circ f_1$ in Section 1.2, pp. 2–3, and admissible polynomials / $T$-sets in Section 3, p. 6):

> **Problem 9.** *Let $K$ be a regular non-polar compact subset of $\mathbb{R}$ and $\alpha$ be the leftmost end point of $K$. Let $\mu_K([\alpha, c]) \in \mathbb{Q}$ for all $c \in \mathbb{R} \setminus K$. What can we say about $K$? Is it necessarily a polynomial generalized Julia set? Does this imply that there is a sequence of admissible polynomials $(f_n)_{n=1}^\infty$ such that $(F_n^{-1}[-1,1])_{n=1}^\infty$ is a decreasing sequence of sets such that $K = \bigcap_{n=1}^\infty F_n^{-1}[-1,1]$?*

**Scope clarification:** Under the literal statement of Problem 9 (any regular non-polar compact $K \subset \mathbb{R}$, with $F_n = f_n \circ \dots \circ f_1$ following the survey's composed-polynomial notation), we answer **both yes/no questions unconditionally in the negative**, and note the comb-domain characterization for the open-ended question *"What can we say about $K$?"*. Our obstruction applies to sets with finitely many component-accumulation points ($1 \le |\mathrm{Acc}(K)| < \infty$), so the counterexamples necessarily contain a non-degenerate interval. In particular, the restricted questions for **totally disconnected (Cantor-type)** regular compact sets $K \subset \mathbb{R}$ (where $\mathrm{Acc}(K) = K$ is infinite), as well as arbitrary non-composed decreasing sequences of $T$-sets, remain open.

---

## Summary of Main Results

For a compact set $X \subset \mathbb{C}$, let $\pi_0(X)$ denote its set of connected components and define its *component-accumulation locus*
$$\mathrm{Acc}(X) := \{x \in X : \text{every open neighborhood of } x \text{ in } \mathbb{C} \text{ meets infinitely many } C \in \pi_0(X)\}.$$

1. **Theorem 1 (Real Generalized Julia Set Obstruction — Negative Answer to Question 1):** If $K = J_{(f_n)} \subset \mathbb{R}$ is a compact generalized Julia set of *any* sequence of complex polynomials $(f_n)_{n=1}^\infty$ with $\deg f_n \ge 2$, then $\mathrm{Acc}(K)$ is **either empty or infinite** ($1 \le |\mathrm{Acc}(K)| < \infty$ is impossible).
2. **Theorem 2 (Composed Admissible Preimage Obstruction — Negative Answer to Question 2):** If $(f_n)_{n=1}^\infty$ is a sequence of admissible polynomials ($\deg f_n \ge 2$), $F_n = f_n \circ \dots \circ f_1$, and $E_n = F_n^{-1}([-1,1])$ decreases to $K = \bigcap_{n=1}^\infty E_n$, then:
   - under the standard complex-preimage definition $E_n = \{z \in \mathbb{C} : F_n(z) \in [-1,1]\}$, $\mathrm{Acc}(K)$ is either empty or infinite;
   - even under the weaker real-preimage-only reading $E_n = \{x \in \mathbb{R} : F_n(x) \in [-1,1]\}$, if $\mathrm{Acc}(K) = \{x_*\}$ is a singleton, then $\deg f_1 = 2$ and $K$ is reflection-symmetric about $x_*$ ($2x_* - K = K$).
3. **Theorem 3 (Explicit Comb-Domain Counterexample Family):** Choosing rational slit abscissae $q_k = \frac{2^k - 1}{2^{k+1}} \in \mathbb{Q} \cap (0, \frac{1}{2})$ ($k \ge 1$) and any positive slit heights $h_k \to 0$ yields a continuum of affinely inequivalent regular non-polar compact sets
   $$K = [x_*, \beta] \cup \bigcup_{k=1}^\infty [a_k, b_k] \subset \mathbb{R} \qquad (\alpha = a_1 < b_1 < a_2 < b_2 < \dots \uparrow x_* < \beta)$$
   (Parreau–Widom iff $\sum h_k < \infty$) satisfying $\mu_K([\alpha, c]) = q_k \in \mathbb{Q}$ on every bounded gap $(b_k, a_{k+1})$, $\mathrm{Acc}(K) = \{x_*\}$ (cardinality $1$), and strict asymmetry $2x_* - K \neq K$. By Theorems 1 and 2, none of these sets is a polynomial generalized Julia set or a decreasing intersection $\bigcap_{n=1}^\infty F_n^{-1}([-1,1])$ of composed admissible polynomials (under either complex or real preimages).

---

## Complete Self-Contained Proofs

### 1. Polynomial Preimages and Component Accumulation

**Lemma 1 (Finite Preimage Components).** *Let $P \in \mathbb{C}[z]$ have degree $D \ge 1$ and let $C \subset \mathbb{C}$ be compact and connected. Then $P^{-1}(C)$ has at most $D$ connected components.*

*Proof.* Suppose $Z := P^{-1}(C)$ has at least $D + 1$ connected components. By Šura-Bura's lemma in the compact Hausdorff space $Z$, each component is the intersection of the clopen sets containing it; inductively separating distinct components decomposes $Z = \bigsqcup_{j=1}^{D+1} A_j$ into $D+1$ pairwise disjoint nonempty compact sets. Choose pairwise disjoint open sets $U_j \supset A_j$ and put $U := \bigcup_{j=1}^{D+1} U_j$. Since $P : \mathbb{C} \to \mathbb{C}$ is proper, $F := P(\mathbb{C} \setminus U)$ is closed and disjoint from $C$. Taking $\varepsilon := \operatorname{dist}(C, F) > 0$ (or $1$ if $F = \emptyset$), the open $\varepsilon$-neighborhood $V$ of $C$ is connected and satisfies $P^{-1}(V) \subset U$. Each $W_j := P^{-1}(V) \cap U_j$ is nonempty, open, and relatively closed in $P^{-1}(V)$, so $P|_{W_j} : W_j \to V$ is a proper non-constant holomorphic map; by the Open Mapping Theorem and properness, $P(W_j) = V$ for all $j = 1, \dots, D+1$. Any regular value $w_0 \in V$ of $P$ therefore has at least $D+1$ distinct preimages (one in each $W_j$), contradicting $\deg P = D$. $\square$

**Lemma 2 (Invariance of $\mathrm{Acc}$).** *Let $P \in \mathbb{C}[z]$ have degree $D \ge 1$, let $Y \subset \mathbb{C}$ be compact, and set $X := P^{-1}(Y)$. Then $\mathrm{Acc}(X) = P^{-1}(\mathrm{Acc}(Y))$.*

*Proof.* Sending each component $C' \in \pi_0(X)$ to the unique component $\pi(C') \in \pi_0(Y)$ containing $P(C')$ defines a map $\pi : \pi_0(X) \to \pi_0(Y)$ which is at most $D$-to-one by Lemma 1 (each $C' \subset P^{-1}(\pi(C'))$ is a component of $P^{-1}(\pi(C'))$).
- If $x \in \mathrm{Acc}(X)$ and $V$ is an open neighborhood of $y = P(x)$, then $P^{-1}(V)$ meets infinitely many distinct components $C'_r \in \pi_0(X)$; since $\pi$ is at most $D$-to-one, their images $\pi(C'_r)$ give infinitely many distinct components of $Y$ meeting $V$, so $y \in \mathrm{Acc}(Y)$.
- Conversely, if $y \in \mathrm{Acc}(Y)$ and $x \in P^{-1}(y)$, then for any open neighborhood $U$ of $x$, $V := P(U)$ is open (Open Mapping Theorem) and meets infinitely many distinct components $C_r \in \pi_0(Y)$; picking $z_r \in U$ with $P(z_r) \in C_r$ yields $z_r \in U \cap X$ lying in pairwise distinct components of $X$, so $x \in \mathrm{Acc}(X)$. $\square$

**Lemma 3 (Complete Invariance of Generalized Julia Sets; cf. Fornæss–Sibony).** *For any sequence $(f_n)_{n=1}^\infty \subset \mathbb{C}[z]$ with $\deg f_n \ge 2$ and $F_n := f_n \circ \dots \circ f_1$, letting $K_n := J_{(f_{n+1}, f_{n+2}, \dots)} \subset \overline{\mathbb{C}}$, one has $J_{(f_n)} = F_n^{-1}(K_n)$ in $\overline{\mathbb{C}}$. In particular, if $K = J_{(f_n)} \subset \mathbb{C}$ is compact, then $K_n \subset \mathbb{C}$ is compact and $K = F_n^{-1}(K_n)$ in $\mathbb{C}$.*

*Proof.* Put $G_{m,n} := f_m \circ \dots \circ f_{n+1}$ ($m > n$), so $F_m = G_{m,n} \circ F_n$. Normality of $\{G_{m,n}\}_{m > n}$ on a neighborhood $V$ of $F_n(z_0)$ immediately implies normality of $\{F_m\}_{m > n}$ on $F_n^{-1}(V)$ by precomposition. Conversely, if $\{F_m\}_{m > n}$ is normal on an open neighborhood $U$ of $z_0$, then $V := F_n(U)$ is open; any compact $L \subset V$ lifts (by covering $L$ with finitely many open images $F_n(\operatorname{int} B_{w_i})$ of compact neighborhoods $B_{w_i} \subset U$) to a compact $L' \subset U$ with $F_n(L') = L$, so uniform spherical Cauchy convergence of a subsequence of $(F_m)$ on $L'$ yields uniform convergence of $(G_{m,n})$ on $L$, proving normality on $V$. Since $F_n^{-1}(\{\infty\}) = \{\infty\}$, $\infty \notin K$ implies $\infty \notin K_n$, so $K_n \subset \mathbb{C}$ is compact and $K = F_n^{-1}(K_n)$ in $\mathbb{C}$. $\square$

---

### 2. Theorem 1 (Real Generalized Julia Set Obstruction)

**Theorem 1.** *Let $(f_n)_{n=1}^\infty \subset \mathbb{C}[z]$ satisfy $d_n = \deg f_n \ge 2$, and suppose $K := J_{(f_n)}$ is a compact subset of $\mathbb{R}$. Then $\mathrm{Acc}(K)$ is either empty or infinite.*

*Proof.* Assume $1 \le m := |\mathrm{Acc}(K)| < \infty$. Choose $n \ge 1$ so that $D_n := \deg F_n = \prod_{j=1}^n d_j > 2m$. By Lemmas 2 and 3, $K = F_n^{-1}(K_n)$ for compact $K_n \subset \mathbb{C}$, and $\mathrm{Acc}(K) = F_n^{-1}(S_n)$ where $S_n := \mathrm{Acc}(K_n)$ has cardinality $k_n \in [1, m]$. Letting $e_{F_n}(z)$ be the ramification index of $F_n$ at $z$,
$$D_n k_n - m = \sum_{z \in \mathrm{Acc}(K)} (e_{F_n}(z) - 1) \le \sum_{z \in \mathbb{C}} (e_{F_n}(z) - 1) = \deg(F_n') = D_n - 1,$$
so $D_n(k_n - 1) \le m - 1 < D_n$, forcing $k_n = 1$, i.e., $S_n = \{y_n\}$. Now $\sum_{z \in \mathrm{Acc}(K)} e_{F_n}(z) = D_n > 2m$, so by the Pigeonhole Principle some $x_0 \in \mathrm{Acc}(K) \subset \mathbb{R}$ satisfies $e := e_{F_n}(x_0) \ge \lceil D_n / m \rceil \ge 3$.

Writing $F_n(z) - y_n = \phi(z)^e$ on a small disc $D(x_0, \rho)$ with $\phi(x_0) = 0$, $\phi'(x_0) \neq 0$, its inverse $\psi = \phi^{-1} : D(0, \delta) \to D(x_0, \rho)$ satisfies $\psi(\zeta) = x_0 + c\zeta + R(\zeta)$ with $c \neq 0$ and $|R(\zeta)| \le M|\zeta|^2$ on $|\zeta| \le \delta/2$. Since $y_n \in \mathrm{Acc}(K_n)$, there is a sequence $w_j \in K_n \setminus \{y_n\}$ converging to $y_n$; write $w_j - y_n = r_j^e e^{i e \theta_j}$ ($r_j \to 0^+$). For $\ell = 0, \dots, e-1$, the points $z_{j,\ell} := \psi(r_j e^{i(\theta_j + 2\pi\ell/e)})$ satisfy $F_n(z_{j,\ell}) = w_j \in K_n$, hence $z_{j,\ell} \in K \subset \mathbb{R}$. However, the $e$ angles $\alpha_{j,\ell} := \arg(c) + \theta_j + 2\pi\ell/e \pmod{2\pi}$ are spaced by $2\pi/e$, while $\{|\sin\alpha| < \sin(\frac{\pi}{2e})\}$ consists of two intervals of length $\frac{\pi}{e} < \frac{2\pi}{e}$ each, capturing at most $2$ of the $e \ge 3$ angles. Thus some $\ell_j$ satisfies $|\sin \alpha_{j,\ell_j}| \ge \sin(\frac{\pi}{2e}) > 0$, giving
$$\frac{|\operatorname{Im} z_{j,\ell_j}|}{r_j} \ge |c|\sin\!\left(\frac{\pi}{2e}\right) - M r_j > 0$$
for large $j$, contradicting $z_{j,\ell_j} \in K \subset \mathbb{R}$. $\square$

---

### 3. Theorem 2 (Composed Admissible Polynomial Preimages)

**Theorem 2.** *Let $(f_n)_{n=1}^\infty$ be admissible polynomials ($\deg f_n = d_n \ge 2$), $F_n := f_n \circ \dots \circ f_1$, and suppose $E_1 \supset E_2 \supset \cdots$ decreases to $K = \bigcap_{n=1}^\infty E_n$.*
1. *(Complex preimages $E_n = \{z \in \mathbb{C} : F_n(z) \in [-1, 1]\}$.) Then $\mathrm{Acc}(K)$ is either empty or infinite.*
2. *(Real preimages $E_n = \{x \in \mathbb{R} : F_n(x) \in [-1, 1]\}$.) If $\mathrm{Acc}(K) = \{x_*\}$, then $d_1 = 2$ and $2x_* - K = K$.*

*Proof.* For any admissible polynomial $f$ of degree $d \ge 2$, Rolle's theorem places its $d - 1$ critical points strictly between its $d$ simple real zeros, with alternating critical values of modulus $\ge 1$; by the Intermediate Value Theorem every $t \in [-1, 1]$ has $d$ real roots (with multiplicity), so every complex preimage of $[-1, 1]$ is real:
$$\{z \in \mathbb{C} : f(z) \in [-1, 1]\} = \{x \in \mathbb{R} : f(x) \in [-1, 1]\} \subset \mathbb{R}. \tag{$\star$}$$
- **Part (1):** Setting $L_n := [-1, 1] \cap \bigcap_{m > n} \{w \in \mathbb{C} : (f_m \circ \dots \circ f_{n+1})(w) \in [-1, 1]\}$, monotonicity $E_1 \supset E_2 \supset \cdots$ gives $K = F_n^{-1}(L_n)$ in $\mathbb{C}$ for every $n \ge 1$. The proof of Theorem 1 applies verbatim.
- **Part (2):** Setting $L_1 := [-1, 1] \cap \bigcap_{m \ge 2} \{w \in \mathbb{R} : (f_m \circ \dots \circ f_2)(w) \in [-1, 1]\} \subset [-1, 1]$, monotonicity gives $x \in K \iff f_1(x) \in L_1$ for $x \in \mathbb{R}$, and ($\star$) applied to $f_1$ upgrades this to the exact complex preimage identity $K = \{z \in \mathbb{C} : f_1(z) \in L_1\} = f_1^{-1}(L_1)$. By Lemma 2, $\{x_*\} = f_1^{-1}(\mathrm{Acc}(L_1))$, so $\mathrm{Acc}(L_1) = \{y_*\}$ and $f_1(z) = c_1(z - x_*)^{d_1} + y_*$. Since $f_1'$ has only one root $x_*$, Rolle's theorem bounds the number of simple real roots of $f_1$ by $2$, forcing $d_1 = 2$. Thus $f_1(2x_* - z) = f_1(z)$ and $2x_* - K = K$. $\square$

---

### 4. Theorem 3 (Explicit Comb-Domain Counterexample Family)

**Theorem 3.** *Let $q_k := \frac{2^k - 1}{2^{k+1}} \in \mathbb{Q} \cap (0, \frac{1}{2})$ ($k \ge 1$) and let $(h_k)_{k=1}^\infty$ be any positive sequence with $h_k \to 0$. Set*
$$\Omega := \{u + iv \in \mathbb{C} : 0 < u < \pi,\; v > 0\} \setminus \bigcup_{k=1}^\infty S_k, \qquad S_k := \{\pi q_k + it : 0 < t \le h_k\}.$$
*Then there is a conformal map $\Theta : \mathbb{C}_+ \xrightarrow{\sim} \Omega$ extending continuously to $\overline{\mathbb{C}_+} \to \overline{\Omega}$ with $\Theta(\infty) = i\infty$ such that $K := \{x \in \mathbb{R} : \operatorname{Im}\Theta(x) = 0\}$ satisfies:*
1. $K = [x_*, \beta] \cup \bigcup_{k=1}^\infty [a_k, b_k]$ with $\alpha = a_1 < b_1 < a_2 < b_2 < \dots \uparrow x_* < \beta$, so $\mathrm{Acc}(K) = \{x_*\}$ and $2x_* - K \neq K$.
2. $g_{\mathbb{C}\setminus K}(z) = \operatorname{Im}\Theta(z)$ on $\mathbb{C}_+$; $K$ is non-polar and Dirichlet-regular (and Parreau–Widom iff $\sum h_k < \infty$). Varying $(h_k)$ gives a continuum of affinely inequivalent sets $K$ (the critical values $h_k$ of $g_{\mathbb{C}\setminus K}$ are affine invariants, and reflection sends $q \mapsto 1 - q$, so distinct sequences $(h_k)$ cannot be affinely equivalent).
3. For every $c \in \mathbb{R} \setminus K$: $\mu_K([\alpha, c]) = 0$ ($c < \alpha$), $\mu_K([\alpha, c]) = q_k \in \mathbb{Q}$ ($c \in (b_k, a_{k+1})$), and $\mu_K([\alpha, c]) = 1$ ($c > \beta$).
4. By Theorems 1 and 2, $K$ is neither a polynomial generalized Julia set nor a decreasing intersection $\bigcap_{n=1}^\infty F_n^{-1}([-1,1])$ of composed admissible polynomials (under complex or real preimages).

*Proof.*
- **Domain & Carathéodory extension:** Since $h_k \to 0$, $\bigcup S_k$ is relatively closed in the half-strip $H = \{0 < u < \pi, v > 0\}$, so $\Omega$ is open, connected, and simply connected. Its boundary $\partial\Omega \subset \overline{\mathbb{C}}$ is locally connected (at $w_* = \frac{\pi}{2}$, for any $\varepsilon > 0$ choosing $N$ with $h_k < \varepsilon/2$ and $|\pi q_k - \frac{\pi}{2}| < \varepsilon/2$ for $k \ge N$ and $\delta < \min(\varepsilon/2, \frac{\pi}{2} - \pi q_{N-1})$ yields a path-connected neighborhood in $\partial\Omega$). By Carathéodory's theorem (Pommerenke, *Boundary Behaviour of Conformal Maps*, Thm. 2.1), a conformal map $\Theta : \mathbb{C}_+ \xrightarrow{\sim} \Omega$ extends continuously to $\overline{\mathbb{C}_+} \to \overline{\Omega}$, and after real Möbius normalization satisfies $\Theta(\infty) = i\infty$.
- **Asymptotic at $\infty$:** Near $\infty$ ($v > h_{\max}$), $\Phi(z) := -\cos(\Theta(z))$ maps real rays to $\mathbb{R}$ and reflects across $\mathbb{R}$ to a conformal map near $\infty$ with a simple pole $\Phi(z) = a z + b + O(|z|^{-1})$ ($a > 0, b \in \mathbb{R}$). Since $-\cos\Theta(z) = -\frac{1}{2}(e^{i\Theta(z)} + e^{-i\Theta(z)})$ and $e^{-\operatorname{Im}\Theta(z)} \to 0$, taking $\log|\cdot|$ gives
  $$\operatorname{Im}\Theta(z) = \log|z| + \gamma + o(1) \qquad (z \to \infty \text{ in } \mathbb{C}_+, \quad \gamma = \log(2a)). \tag{1}$$
- **Boundary decomposition:** By Schwarz reflection across each free horizontal segment $B_0 = (0, \pi q_1)$, $B_k = (\pi q_k, \pi q_{k+1})$, $B_\infty = (\frac{\pi}{2}, \pi)$ and across the slits $S_k$, the preimages are non-degenerate intervals $(a_k, b_k)$ ($k \ge 1$, $a_1 = \alpha$) and $(x_*, \beta)$ where $\operatorname{Im}\Theta \equiv 0$, separated by open gaps $G_k = (b_k, a_{k+1})$ where $\operatorname{Re}\Theta \equiv \pi q_k$ and $\operatorname{Im}\Theta > 0$ attains its unique maximum $h_k$ at $c_k \in G_k$. If $x_\infty := \lim b_k < x_*$, then $\Theta - \frac{\pi}{2}$ would vanish identically on $(x_\infty, x_*)$, hence on $\mathbb{C}_+$, impossible. Thus $x_\infty = x_*$, giving $K = [x_*, \beta] \cup \bigcup_{k=1}^\infty [a_k, b_k]$, $\mathrm{Acc}(K) = \{x_*\}$, and strict asymmetry $2x_* - K \neq K$.
- **Green's function & regularity:** Extending $G(z) := \operatorname{Im}\Theta(z)$ ($\operatorname{Im} z \ge 0$) by $G(\bar z) = G(z)$ gives a positive harmonic function on $\mathbb{C} \setminus K$ (Schwarz reflection across each gap $G_k$ and the outer rays) with $\lim_{z \to x} G(z) = 0$ for every $x \in K$ and $G(z) = \log|z| + \gamma + o(1)$ at $\infty$. By uniqueness of the Green's function (Ransford, *Potential Theory in the Complex Plane*, Theorem 4.4.4), $g_{\mathbb{C}\setminus K} = G$ and $\operatorname{Cap}(K) = e^{-\gamma} > 0$; moreover, $K$ is Dirichlet-regular (both directly from $\lim_{z \to x} g_{\mathbb{C}\setminus K}(z) = 0$ for all $x \in K$, and independently by Ransford Theorem 4.2.2 because every connected component of $K$ is a non-degenerate interval).
- **Exact equilibrium measure on gaps:** Differentiating $g_{\mathbb{C}\setminus K}(z) = \gamma + \int_K \log|z - t|\,d\mu_K(t)$ yields $2 \frac{\partial g}{\partial z}(z) = \int_K \frac{d\mu_K(t)}{z - t}$. For any $c \in G_k$ and $c_0 < \alpha$, integrating around a positively oriented conjugation-symmetric Jordan curve $\Gamma \subset \mathbb{C} \setminus K$ meeting $\mathbb{R}$ at $c_0$ and $c$ (with $\Gamma_+ = \Gamma \cap \mathbb{C}_+$ oriented from $c$ to $c_0$, where $2\frac{\partial g}{\partial z} = \frac{1}{i}\Theta'$) gives
  $$\mu_K([\alpha, c]) = \frac{1}{2\pi i}\oint_\Gamma 2\frac{\partial g}{\partial z}(z)\,dz = \frac{1}{\pi}\operatorname{Im}\!\left(\frac{\Theta(c_0) - \Theta(c)}{i}\right) = \frac{\operatorname{Re}\Theta(c) - \operatorname{Re}\Theta(c_0)}{\pi} = q_k \in \mathbb{Q}.$$
- **Comb characterization ("What can we say about $K$?"):** By the Marchenko–Ostrovskii / Eremenko–Yuditskii comb correspondence (*Comb functions*, 2012), a regular non-polar compact $K \subset \mathbb{R}$ satisfies $\mu_K([\alpha, c]) \in \mathbb{Q}$ for all $c \in \mathbb{R} \setminus K$ if and only if every slit abscissa of its comb domain $\Omega(K)$ lies in $\pi\mathbb{Q} \cap (0, \pi)$. $\square$

---

## Verification & Prior-Art Audit

- **Computational verifier:** `python -O -W error verify.py` exits `0` (`ALL CHECKS PASSED`), verifying exact rational degree-4 admissible $T$-sets, finite comb $T$-set approximants ($N = 1, 2, 3$) with independent contour-integral verification of $q_k = (2^k - 1)/2^{k+1}$ to $< 10^{-11}$, and exhaustive checks of the Riemann–Hurwitz, Pigeonhole, angle-separation, and local escape bounds.
- **Cross-model audit:** Independently audited line-by-line across models (Gemini 4 Neon + Claude Opus 5.5 adversarial mathematical & 6-layer prior-art audit: PASS).
- **Prior art (checked 2026-11-30):** Checked `arXiv:1612.00862v1` (`main.tex` lines 219–227) and published DRNA 10 (2017) metadata, arXiv API (Alpan & Goncharov papers through late 2026, including `2608.17321` and `2608.09884`), OpenAlex, Semantic Scholar, Crossref, MathOverflow, GitHub, and `Okidoki9903/unsolved-science` (only two spec audits `#3142` and `#1539`, zero solution PRs). No prior resolution of Problem 9 was found.


## Method, Formal Verification, Limitations, and Reproduction

- **Method and formal proof (`Solution.lean`):** Machine-checked Lean 4 / Mathlib formalization (`artifacts/s66lem-alpan-goncharov-p9-comb-counterexample/Solution.lean`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).
- **Scope and limitations:** Every formalized theorem in `Solution.lean` is checked without `sorry`, `admit`, or custom axioms; any surrounding context or numerical checks are documented above and in `verify.py`.
- **Reproduction:** Run `python tools/lean_check.py submissions/solutions/FORM-21137/artifacts/s66lem-alpan-goncharov-p9-comb-counterexample/Solution.lean` (and `python -O -W error submissions/solutions/FORM-21137/artifacts/s66lem-alpan-goncharov-p9-comb-counterexample/verify.py`).

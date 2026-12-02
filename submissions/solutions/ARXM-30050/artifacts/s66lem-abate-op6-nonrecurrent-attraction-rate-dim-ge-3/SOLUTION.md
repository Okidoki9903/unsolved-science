# [ARXM-30050] Solution: Unconditional Disproof of Abate (2011) Open Problem OP6 in All Dimensions n >= 3 (Plus Projective Degree Refutation of Favre-Wulcan 2012 & 3x3 Spectral Classification)

**Catalog ID:** `ARXM-30050`  
**Primary Source:** Marco Abate, *Open problems in local discrete holomorphic dynamics*, `arXiv:1107.4876v1` (25 July 2011); published in *Analysis and Mathematical Physics* **1** (2011), 261–287.  
**Target Problem:** **Open Problem (OP6)** (Section 2.1, *Non-invertible systems: asymptotic attraction rate*, attributed in the survey to Mattias Jonsson).  
**Verdict:** **DISPROVED UNCONDITIONALLY IN EVERY DIMENSION $n \ge 3$** (completing the exact dimension dichotomy with $n = 1$ trivial and $n = 2$ proved affirmatively by Gignac–Ruggiero, *Indiana Univ. Math. J.* 2014).  
**Bonus Results Proved:**
1. **Finite superattracting dominant polynomial germ counterexample** $f_n \in \mathrm{End}(\mathbb{C}^n, O)$ ($f_n^{-1}(O)$ isolated at $O$) in every dimension $n \ge 3$, whose attraction-rate sequence $\{c(f_n^k)\}_{k \ge 1}$ satisfies no linear recurrence over $\mathbb{C}$—not even eventually, and not even along any arithmetic progression $k = q m + r_0$.
2. **Global projective degree refutation:** An explicit dominant polynomial monomial map $g_n \colon \mathbb{C}^n \to \mathbb{C}^n$ ($n \ge 3$) whose exponent matrix has a strictly dominant simple real Perron eigenvalue $\rho_1 = 3 > \sqrt{2} = |\rho_2| = |\rho_3|$ (and $\lambda_1^2 > \lambda_0 \lambda_2$), yet whose projective degree sequence $\{\deg_{\mathbb{P}^n}(g_n^k)\}_{k \ge 1}$ satisfies no linear recurrence over $\mathbb{C}$—directly refuting the published remark of Favre–Wulcan (*Indiana Univ. Math. J.* **61**(2), 2012, p. 496; `arXiv:1011.2854v2`) that $|\rho_1| > |\rho_2|$ suffices for $\deg_1(\phi_A^k)$ to satisfy a linear recurrence, and proving that $g_n$ admits no $1$-stable compact Kähler model dominating $\mathbb{P}^n$ despite being strongly algebraically stable on $(\mathbb{P}^1)^n$.
3. **Complete spectral classification (Theorem 4):** Necessary and sufficient conditions for an arbitrary nonsingular nonnegative integer matrix $A \in M_3(\mathbb{Z}_{\ge 0})$ ($\det A \ne 0$) to have linearly recurrent local attraction rates $\{c(f_A^k)\}$ or projective degrees $\{\deg_{\mathbb{P}^3}(f_A^k)\}$.

---

## 1. Verbatim Primary Source Statement (`arXiv:1107.4876v1`)

From `main.tex` of the arXiv source tarball of `arXiv:1107.4876v1`:

**Definitions (Section 2, lines 696–713):**
```tex
\begin{definition}
\label{def:2.he}
The \emph{homogeneous expansion} of a $f\in\End(\C^n,O)$ is the expansion
\[
f(z)=\sum_{j\ge c(f)} P_j(z)
\]
where $c(f)\ge 1$ is the \emph{order} of~$f$, and $P_j$ is an $n$-tuple of homogeneous
polynomials of degree~$j$ (and we are of course assuming that $P_{c(f)}\not\equiv O$). 
Furthermore, we shall say that $f$ is \emph{dominant} if $\det\hbox{Jac}(f)\not\equiv O$. 
\end{definition}

\subsection{Non-invertible systems: asymptotic attraction rate}
\label{sec:2.1}

A discrete holomorphic local dynamical system $f\in\End(\C^n,O)$ is invertible if and only if
the differential $df_O$ is; therefore $f$ is non-invertible if and only if 0 is an eigenvalue of $df_O$. 
In particular, we shall also say that $f$ is \emph{superattracting} if $df_O\equiv O$, i.e., 
if $c(f)\ge 2$.
```

**Open Problem (OP6) and Motivation (Section 2.1, lines 749–767):**
```tex
Roughly speaking, the order of a germ may be thought of as a sort of analog of the degree
of a polynomial map: the former somewhat measure the rate of attraction of the origin, while
the latter measure the rate of attraction of infinity. For the sequence of the degree of the
iterates of a polynomial map, Favre and Jonsson \cite{FJ2} have proved the following

\begin{theorem}[Favre-Jonsson, 2011 \cite{FJ2}]
\label{th:2.FJ2}
Let  $F\colon\C^2\to\C^2$ be a polynomial map. Then the sequence $\{\deg F^j\}_{j\in\N}$
satisfies a linear recursion formula with integer coefficients.
\end{theorem}

We can then wonder whether a similar property holds for the sequence of orders of the iterates
of a germ:

\begin{itemize}
\item[(OP6)] \emph{Let $f\in\End(\C^n,O)$ be non-invertible and dominant. Is it true that the sequence 
$\{c(f^k)\}_{k\in\N}$ satisfies, at least for $k$ large enough, a linear recursion formula
with integer coefficients?}
\end{itemize}
```

---

## 3. Complete Self-Contained Proofs

Throughout, $\mathbb{N} = \{1, 2, 3, \dots\}$ and $\mathbf{1} = (1, 1, 1)^T \in \mathbb{Z}^3$. A sequence $\{a_k\}_{k \ge 1}$ of complex numbers *eventually satisfies a linear recurrence over $\mathbb{C}$* (resp. *over $\mathbb{Z}$*) if there exist $d \ge 1$, $k_0 \ge 1$, and constants $\alpha_0, \dots, \alpha_{d-1} \in \mathbb{C}$ (resp. $\mathbb{Z}$) such that
$$a_{k+d} + \alpha_{d-1} a_{k+d-1} + \cdots + \alpha_0 a_k = 0 \qquad \text{for all } k \ge k_0.$$

### 3.1 Core Analytic Machinery (Zero Black Boxes)

**Lemma 1 (Bounded Exponential-Polynomial Reduction).**  
*Let $M \ge 0$, let $\beta_1, \dots, \beta_M \in \mathbb{C}^*$ be pairwise distinct nonzero complex numbers, and let $Q_1, \dots, Q_M \in \mathbb{C}[x]$ be nonzero polynomials. Suppose the sequence*
$$u_m := \sum_{j=1}^M Q_j(m)\, \beta_j^m \qquad (m \ge m_0)$$
*is bounded as $m \to \infty$ (i.e., $\sup_{m \ge m_0} |u_m| < \infty$). Then:*
1. *$|\beta_j| \le 1$ for every $j \in \{1, \dots, M\}$;*
2. *for every $j$ with $|\beta_j| = 1$, $\deg(Q_j) = 0$ (i.e., $Q_j$ is a constant $a_j \in \mathbb{C}^*$).*

*Proof.* If $M = 0$, the conclusion is vacuous. Assume $M \ge 1$ and set $\Lambda := \max_{1 \le j \le M} |\beta_j| > 0$, $J := \{j \in \{1, \dots, M\} : |\beta_j| = \Lambda\}$, and $D := \max_{j \in J} \deg(Q_j) \ge 0$. Suppose for contradiction that either $\Lambda > 1$, or ($\Lambda = 1$ and $D \ge 1$). In both cases, $\Lambda^m m^D \to +\infty$ as $m \to \infty$.

For each $j \in J$, write $c_j \in \mathbb{C}$ for the coefficient of $m^D$ in $Q_j(m)$ (so $c_{j_0} \ne 0$ for at least one $j_0 \in J$) and set $\eta_j := \beta_j / \Lambda \in S^1$. Since the $\beta_j$ are pairwise distinct, the $\eta_j$ ($j \in J$) are pairwise distinct points on the unit circle. Dividing $u_m$ by $\Lambda^m m^D$ yields
$$\frac{u_m}{\Lambda^m m^D} = \sum_{j \in J} c_j \eta_j^m + \varepsilon_m,$$
where
$$\varepsilon_m = \sum_{j \in J} \frac{Q_j(m) - c_j m^D}{m^D}\,\eta_j^m + \sum_{j \notin J} \frac{Q_j(m)}{m^D}\left(\frac{\beta_j}{\Lambda}\right)^m \xrightarrow{m \to \infty} 0,$$
because $\deg(Q_j - c_j m^D) < D$ for $j \in J$ and $|\beta_j / \Lambda| < 1$ for $j \notin J$. Since $u_m$ is bounded and $\Lambda^m m^D \to \infty$, we have $u_m / (\Lambda^m m^D) \to 0$, and therefore
$$\lim_{m \to \infty} \sum_{j \in J} c_j \eta_j^m = 0.$$
Multiplying by $\eta_{j_0}^{-m}$ (which has $|\eta_{j_0}^{-m}| = 1$) and taking the Cesàro mean over $m = m_0, \dots, m_0 + N - 1$ gives
$$\lim_{N \to \infty} \frac{1}{N} \sum_{m=m_0}^{m_0+N-1} \eta_{j_0}^{-m} \sum_{j \in J} c_j \eta_j^m = 0.$$
On the other hand, expanding the finite sum over $j \in J$,
$$\frac{1}{N} \sum_{m=m_0}^{m_0+N-1} \eta_{j_0}^{-m} \sum_{j \in J} c_j \eta_j^m = c_{j_0} + \sum_{j \in J \setminus \{j_0\}} c_j \cdot \frac{1}{N} \sum_{m=m_0}^{m_0+N-1} (\eta_j / \eta_{j_0})^m.$$
For every $j \in J \setminus \{j_0\}$, we have $\zeta_j := \eta_j / \eta_{j_0} \in S^1 \setminus \{1\}$, so the finite geometric series gives
$$\left|\frac{1}{N} \sum_{m=m_0}^{m_0+N-1} \zeta_j^m\right| = \frac{|\zeta_j^{m_0} - \zeta_j^{m_0+N}|}{N |1 - \zeta_j|} \le \frac{2}{N |1 - \zeta_j|} \xrightarrow{N \to \infty} 0.$$
Hence the Cesàro mean converges to $c_{j_0}$, giving $c_{j_0} = 0$, a contradiction. $\square$

---

**Lemma 2 (Non-Recurrence of $R \rho^{qm+r_0} |\sin((qm+r_0)\theta + \psi)|$).**  
*Let $\theta \in \mathbb{R}$ satisfy $\theta / \pi \notin \mathbb{Q}$, let $\psi \in \mathbb{R}$, let $\rho > 0$ and $R > 0$, and let $q \in \mathbb{Z}_{\ge 1}$, $r_0 \in \mathbb{Z}_{\ge 0}$. Then the sequence*
$$b_m := R \cdot \rho^{q m + r_0}\,\bigl|\sin\bigl((q m + r_0)\theta + \psi\bigr)\bigr| \qquad (m \ge 0)$$
*does not eventually satisfy any linear recurrence over $\mathbb{C}$.*

*Proof.* Set $\alpha := q\theta$ and $\phi := r_0 \theta + \psi$. Since $q \in \mathbb{Z}_{\ge 1}$ and $\theta/\pi \notin \mathbb{Q}$, we still have $\alpha/\pi \notin \mathbb{Q}$. Suppose for contradiction that $\{b_m\}$ satisfies a linear recurrence over $\mathbb{C}$ for all $m \ge m_0$. By the standard closed-form theorem for homogeneous linear recurrences over $\mathbb{C}$ (Jordan normal form of the companion matrix, omitting any zero-eigenvalue terms for sufficiently large $m$), there exist $m_1 \ge m_0$, $M \ge 0$, pairwise distinct $\gamma_1, \dots, \gamma_M \in \mathbb{C}^*$, and nonzero polynomials $P_1, \dots, P_M \in \mathbb{C}[x]$ such that
$$b_m = \sum_{j=1}^M P_j(m) \gamma_j^m \qquad \text{for all } m \ge m_1.$$
Dividing by $R \rho^{r_0} (\rho^q)^m > 0$ and putting $\beta_j := \gamma_j / \rho^q \in \mathbb{C}^*$ and $Q_j(m) := P_j(m)/(R \rho^{r_0})$, we obtain
$$u_m := |\sin(m\alpha + \phi)| = \sum_{j=1}^M Q_j(m) \beta_j^m \qquad \text{for all } m \ge m_1.$$
Since $0 \le u_m \le 1$, Lemma 1 applies: $|\beta_j| \le 1$ for all $j$, and for $j \in J_1 := \{j : |\beta_j| = 1\}$ we have $Q_j(m) \equiv a_j \in \mathbb{C}^*$ and $\beta_j = e^{i\omega_j}$ for some $\omega_j \in [0, 2\pi)$. Setting $s := |J_1|$ and absorbing all $|\beta_j| < 1$ terms into $\delta_m$, we get
$$u_m = \sum_{j \in J_1} a_j e^{i m \omega_j} + \delta_m \qquad (m \ge m_1), \qquad \lim_{m \to \infty} \delta_m = 0. \tag{1}$$

Now consider the $2\pi$-periodic, even, Lipschitz continuous function $h(t) := |\sin t|$. Its Fourier coefficients are
$$c_n = \frac{1}{2\pi} \int_0^{2\pi} |\sin t|\, e^{-i n t}\,dt = \begin{cases} 0 & \text{if } n \text{ is odd}, \\[4pt] \displaystyle -\frac{2}{\pi(4r^2 - 1)} & \text{if } n = 2r \ (r \in \mathbb{Z}). \end{cases}$$
Indeed, $h(t+\pi) = h(t)$ kills odd $n$, and for $n = 2r$,
$$c_{2r} = \frac{1}{\pi} \int_0^\pi \sin t \cos(2rt)\,dt = \frac{1}{2\pi} \int_0^\pi \bigl(\sin((2r+1)t) - \sin((2r-1)t)\bigr)\,dt = \frac{1}{2\pi}\left(\frac{2}{2r+1} - \frac{2}{2r-1}\right) = -\frac{2}{\pi(4r^2 - 1)}.$$
In particular, $c_{2r} \ne 0$ for every $r \in \mathbb{Z}$, and the Fourier series is absolutely summable:
$$\sum_{r=-\infty}^{\infty} |c_{2r}| = \frac{2}{\pi} + \frac{4}{\pi}\sum_{r=1}^{\infty} \frac{1}{(2r-1)(2r+1)} = \frac{2}{\pi} + \frac{2}{\pi} = \frac{4}{\pi} < \infty.$$
Because $h$ is continuous and its Fourier series is absolutely summable, the series converges uniformly to $h$:
$$|\sin t| = \sum_{p=-\infty}^{\infty} c_{2p}\, e^{2 i p t} \qquad \text{for all } t \in \mathbb{R}. \tag{2}$$

We compute the Cesàro limit
$$L(r) := \lim_{N \to \infty} \frac{1}{N} \sum_{m=m_1}^{m_1+N-1} u_m\, e^{-2 i r (m\alpha + \phi)}$$
in two ways for $r \in \{0, 1, \dots, s\}$.

*First evaluation (via (2)):* Fix any $r \in \mathbb{Z}_{\ge 0}$ and $\varepsilon > 0$. By absolute summability of (2), choose $P \ge r$ such that $\sum_{|p| > P} |c_{2p}| < \varepsilon / 2$. Substituting $t = m\alpha + \phi$ into (2) and isolating the $p = r$ term,
$$\left| \frac{1}{N}\sum_{m=m_1}^{m_1+N-1} u_m e^{-2ir(m\alpha+\phi)} - c_{2r} \right| \le \sum_{\substack{|p| \le P \\ p \ne r}} |c_{2p}| \left|\frac{1}{N}\sum_{m=m_1}^{m_1+N-1} e^{2 i (p - r) m \alpha}\right| + \sum_{|p| > P} |c_{2p}|.$$
For every $p \ne r$, since $\alpha/\pi \notin \mathbb{Q}$, we have $2(p - r)\alpha \notin 2\pi\mathbb{Z}$, so $e^{2i(p-r)\alpha} \ne 1$ and the geometric series yields
$$\left|\frac{1}{N}\sum_{m=m_1}^{m_1+N-1} e^{2 i (p - r) m \alpha}\right| \le \frac{2}{N |1 - e^{2i(p-r)\alpha}|} \xrightarrow{N \to \infty} 0.$$
Thus the finite sum over $|p| \le P, p \ne r$ is $< \varepsilon/2$ for all sufficiently large $N$, proving
$$L(r) = c_{2r} = -\frac{2}{\pi(4r^2 - 1)} \ne 0 \qquad \text{for every } r \in \mathbb{Z}_{\ge 0}. \tag{3}$$

*Second evaluation (via (1)):* Consider the $s + 1$ points $e^{2 i r \alpha} \in S^1$ for $r = 0, 1, \dots, s$. They are pairwise distinct: if $e^{2 i r_1 \alpha} = e^{2 i r_2 \alpha}$ with $r_1 \ne r_2$, then $2(r_1 - r_2)\alpha \in 2\pi\mathbb{Z}$, contradicting $\alpha/\pi \notin \mathbb{Q}$. Since $|J_1| = s < s + 1$, by the Pigeonhole Principle there exists $r^* \in \{0, 1, \dots, s\}$ such that
$$e^{2 i r^* \alpha} \ne e^{i \omega_j} \qquad \text{for every } j \in J_1.$$
Substituting (1) into the Cesàro mean for $r = r^*$,
$$\frac{1}{N}\sum_{m=m_1}^{m_1+N-1} u_m e^{-2 i r^* (m\alpha + \phi)} = e^{-2 i r^* \phi} \sum_{j \in J_1} a_j \cdot \frac{1}{N}\sum_{m=m_1}^{m_1+N-1} e^{i m (\omega_j - 2 r^* \alpha)} + \frac{1}{N}\sum_{m=m_1}^{m_1+N-1} \delta_m e^{-2 i r^* (m\alpha + \phi)}.$$
Every term in the first sum vanishes as $N \to \infty$ by the geometric series (since $e^{i(\omega_j - 2r^*\alpha)} \ne 1$), and the second sum vanishes as $N \to \infty$ because $\delta_m \to 0$. Hence $L(r^*) = 0$, contradicting (3). $\square$

---

**Lemma 3 (Algebraic Non-Integrality Criterion & Exact Lyapunov Invariant).**  
1. *Let $p, q \in \mathbb{Z}$ with $q \ge 1$ and $p^2 < 4q$, and let $\mu = \frac{p + i\sqrt{4q - p^2}}{2} = \sqrt{q}\, e^{i\theta}$ ($\theta \in (0, \pi)$). Then $\theta/\pi \notin \mathbb{Q}$ if and only if $p^2 \notin \{0, q, 2q, 3q\}$. In particular, for $p = \pm 1, q = 2$, we have $\theta/\pi \notin \mathbb{Q}$.*
2. *Let $\{y_k\}_{k \ge 0}$ be a real sequence satisfying $y_{k+2} + \sigma y_{k+1} + 2 y_k = 0$ with $\sigma \in \{+1, -1\}$. Define the quadratic form*
   $$Q_\sigma(x, y) := \frac{8 x^2 + 4\sigma x y + 4 y^2}{7}.$$
   *Then $Q_\sigma(y_{k+1}, y_{k+2}) = 2\, Q_\sigma(y_k, y_{k+1})$ for all $k \ge 0$, and consequently*
   $$|y_k| \le \sqrt{Q_\sigma(y_0, y_1)}\, 2^{k/2} \qquad \text{for all } k \ge 0.$$

*Proof.*  
(1) Put $\zeta := \mu / \bar\mu = e^{2 i \theta}$. Then $\zeta \bar\zeta = 1$ and
$$\zeta + \bar\zeta = \frac{\mu^2 + \bar\mu^2}{q} = \frac{(\mu + \bar\mu)^2 - 2\mu\bar\mu}{q} = \frac{p^2 - 2q}{q} = \frac{p^2}{q} - 2 \in \mathbb{Q}.$$
Thus $\zeta$ is a root of the monic rational polynomial $P(T) := T^2 - \left(\frac{p^2}{q} - 2\right) T + 1 \in \mathbb{Q}[T]$. Since $\mu \notin \mathbb{R}$ and $p^2 < 4q$, we have $\zeta \notin \{1, -1\}$ unless $p = 0$ (where $\zeta = -1$, $\theta = \pi/2 \in \pi\mathbb{Q}$). For $p \ne 0$, $\zeta \notin \mathbb{R}$, so $P(T)$ is the minimal polynomial of $\zeta$ over $\mathbb{Q}$.
- If $\theta/\pi \in \mathbb{Q}$, then $\zeta = e^{2i\theta}$ is a root of unity, hence an algebraic integer, so its minimal polynomial $P(T)$ must lie in $\mathbb{Z}[T]$, i.e., $p^2/q - 2 \in \mathbb{Z}$. Since $0 < p^2 < 4q$, this forces $p^2/q \in \{1, 2, 3\}$, i.e., $p^2 \in \{q, 2q, 3q\}$.
- Conversely, if $p^2 \in \{0, q, 2q, 3q\}$, then $2\cos(2\theta) = p^2/q - 2 \in \{-2, -1, 0, 1\}$, giving $2\theta \in \{\pi, 2\pi/3, \pi/2, \pi/3\} \pmod{2\pi}$, so $\theta/\pi \in \mathbb{Q}$.

For $p = \pm 1, q = 2$, $p^2 = 1 \notin \{0, 2, 4, 6\}$, so $\theta/\pi \notin \mathbb{Q}$ (explicitly, $P(T) = T^2 + \frac{3}{2} T + 1 \notin \mathbb{Z}[T]$).

(2) Substituting $y_{k+2} = -\sigma y_{k+1} - 2 y_k$ into $7 Q_\sigma(y_{k+1}, y_{k+2})$ (using $\sigma^2 = 1$):
$$\begin{aligned}
7 Q_\sigma(y_{k+1}, y_{k+2})
&= 8 y_{k+1}^2 + 4\sigma y_{k+1}(-\sigma y_{k+1} - 2 y_k) + 4(-\sigma y_{k+1} - 2 y_k)^2 \\
&= 8 y_{k+1}^2 - 4 y_{k+1}^2 - 8\sigma y_k y_{k+1} + 4 y_{k+1}^2 + 16\sigma y_k y_{k+1} + 16 y_k^2 \\
&= 16 y_k^2 + 8\sigma y_k y_{k+1} + 8 y_{k+1}^2 = 2 \cdot 7 Q_\sigma(y_k, y_{k+1}).
\end{aligned}$$
By induction, $Q_\sigma(y_k, y_{k+1}) = 2^k Q_\sigma(y_0, y_1)$ for all $k \ge 0$. Finally,
$$7 Q_\sigma(y_k, y_{k+1}) = 7 y_k^2 + (y_k + 2\sigma y_{k+1})^2 \ge 7 y_k^2,$$
whence $y_k^2 \le Q_\sigma(y_k, y_{k+1}) = 2^k Q_\sigma(y_0, y_1)$, giving $|y_k| \le \sqrt{Q_\sigma(y_0, y_1)}\, 2^{k/2}$. $\square$

---

### 3.2 Theorem 1 — Unconditional Disproof of Abate (2011) Open Problem OP6 in Every Dimension $n \ge 3$

**Theorem 1.**  
*For every integer $n \ge 3$, define the polynomial monomial endomorphism $f_{0,n} \in \mathrm{End}(\mathbb{C}^n, O)$ by*
$$f_{0,n}(z_1, z_2, z_3, z_4, \dots, z_n) := \bigl(z_2 z_3,\; z_1^2 z_2,\; z_2^4 z_3,\; z_4^4, \dots, z_n^4\bigr).$$
*Then:*
1. *$f_{0,n}$ is superattracting (hence non-invertible, with $c(f_{0,n}) = 2$) and dominant ($\det\mathrm{Jac}(f_{0,n}) \not\equiv 0$);*
2. *the asymptotic attraction rate is $c_\infty(f_{0,n}) = 3$;*
3. *the sequence of orders $\{c(f_{0,n}^k)\}_{k \ge 1}$ does not eventually satisfy any linear recurrence over $\mathbb{C}$ (in particular, not over $\mathbb{Z}$), nor does any arithmetic progression subsequence $\{c(f_{0,n}^{q m + r_0})\}_{m \ge 1}$ ($q \in \mathbb{Z}_{\ge 1}$, $r_0 \in \mathbb{Z}_{\ge 0}$).*

*Proof.* Let
$$A := \begin{pmatrix} 0 & 1 & 1 \\ 2 & 1 & 0 \\ 0 & 4 & 1 \end{pmatrix} \in M_3(\mathbb{Z}_{\ge 0}).$$
The first three coordinates of $f_{0,n}$ form the monomial map $f_0(z_1, z_2, z_3) = (z_2 z_3, z_1^2 z_2, z_2^4 z_3) = z^A$, and the remaining $n - 3$ coordinates decouple as $z_j \mapsto z_j^4$.

*Step 1 (Superattracting and dominant).* Every component of $f_{0,n}$ is a monomial of degree $\ge 2$ (specifically, degrees $2, 3, 5, 4, \dots, 4$), so $c(f_{0,n}) = 2 \ge 2$ and $f_{0,n}$ is superattracting. Moreover, $\det A = 0 - 1(2 - 0) + 1(8 - 0) = 6 \ne 0$, and directly
$$\det\mathrm{Jac}(f_{0,n}) = \det\begin{pmatrix} 0 & z_3 & z_2 \\ 2 z_1 z_2 & z_1^2 & 0 \\ 0 & 4 z_2^3 z_3 & z_2^4 \end{pmatrix} \prod_{j=4}^n (4 z_j^3) = 6 z_1 z_2^5 z_3 \prod_{j=4}^n (4 z_j^3) \not\equiv 0.$$
Thus $f_{0,n}$ is dominant.

*Step 2 (Exact spectral decomposition of $r(k) := A^k \mathbf{1}$).* Since $f_0^k(z) = z^{A^k}$, the order of the $i$-th coordinate of $f_0^k$ ($i \in \{1, 2, 3\}$) is the $i$-th row sum $r_i(k) := (A^k \mathbf{1})_i$, while for $j \ge 4$ the order of the $j$-th coordinate of $f_{0,n}^k$ is $4^k$. Hence
$$c(f_{0,n}^k) = \min\bigl(r_1(k),\; r_2(k),\; r_3(k),\; 4^k\bigr) \qquad (\text{omitting } 4^k \text{ when } n = 3).$$

The characteristic polynomial of $A$ is
$$\chi_A(t) = \det(t I - A) = t(t-1)^2 - 2(t-1) - 8 = t^3 - 2t^2 - t - 6 = (t - 3)(t^2 + t + 2).$$
Its eigenvalues are $\lambda = 3$, $\mu = \frac{-1 + i\sqrt{7}}{2} = \sqrt{2}\, e^{i\theta_A}$, and $\bar\mu = \frac{-1 - i\sqrt{7}}{2}$ ($\theta_A \in (\pi/2, \pi)$, $\cos\theta_A = -\frac{1}{2\sqrt{2}}$). By Lemma 3(1) (with $p = -1, q = 2$), $\theta_A / \pi \notin \mathbb{Q}$.

Direct matrix multiplication confirms that $v := (1, 1, 2)^T$ and $u^T := (2, 3, 1)$ satisfy $A v = 3 v$ and $u^T A = 3 u^T$, with $u^T v = 7$ and $u^T \mathbf{1} = 6$. Decompose $\mathbf{1}$ along $\mathbb{R}^3 = \mathbb{R} v \oplus \ker(u^T)$:
$$\mathbf{1} = \frac{6}{7} v + w, \qquad w := \mathbf{1} - \frac{6}{7} v = \frac{1}{7}(1, 1, -5)^T \in \ker(u^T).$$
Since $\ker(u^T)$ is $A$-invariant and $\chi_A(t) = (t-3)(t^2+t+2)$, the restriction of $A^2 + A + 2I$ to $\ker(u^T)$ is identically zero. Thus $w(k) := A^k w$ satisfies $w(k+2) + w(k+1) + 2 w(k) = 0$ for all $k \ge 0$, with $w(0) = \frac{1}{7}(1, 1, -5)^T$ and $w(1) = A w = \frac{1}{7}(-4, 3, -1)^T$, and
$$r_1(k) = \frac{6}{7}\cdot 3^k + w_1(k), \qquad r_2(k) = \frac{6}{7}\cdot 3^k + w_2(k), \qquad r_3(k) = \frac{12}{7}\cdot 3^k + w_3(k). \tag{4}$$

*Step 3 (Exact dominance of $r_3(k)$ and $4^k$ over $\min(r_1(k), r_2(k))$ for all $k \ge 1$).* Applying Lemma 3(2) with $\sigma = +1$:
- For $y_k := w_3(k) - w_1(k)$: $y_0 = -6/7$, $y_1 = 3/7$, so $Q_{+1}(y_0, y_1) = \frac{8(36) + 4(-18) + 4(9)}{7 \cdot 49} = \frac{252}{7 \cdot 49} = \frac{36}{49} = \left(\frac{6}{7}\right)^2$, giving $|w_3(k) - w_1(k)| \le \frac{6}{7} 2^{k/2}$ for all $k \ge 0$.
- For $y_k := w_3(k) - w_2(k)$: $y_0 = -6/7$, $y_1 = -4/7$, so $Q_{+1}(y_0, y_1) = \frac{8(36) + 4(24) + 4(16)}{7 \cdot 49} = \frac{448}{7 \cdot 49} = \frac{64}{49} = \left(\frac{8}{7}\right)^2$, giving $|w_3(k) - w_2(k)| \le \frac{8}{7} 2^{k/2}$ for all $k \ge 0$.
- For $w_1(k)$: $Q_{+1}(1/7, -4/7) = \frac{8 - 16 + 64}{7 \cdot 49} = \frac{8}{49}$, giving $|w_1(k)| \le \frac{2\sqrt{2}}{7} 2^{k/2}$.

Therefore, for **every** $k \ge 1$:
$$r_3(k) - r_1(k) = \frac{6}{7}\cdot 3^k + (w_3(k) - w_1(k)) \ge \frac{6}{7}\bigl(3^k - 2^{k/2}\bigr) > 0,$$
$$r_3(k) - r_2(k) = \frac{6}{7}\cdot 3^k + (w_3(k) - w_2(k)) \ge \frac{2}{7}\bigl(3 \cdot 3^k - 4 \cdot 2^{k/2}\bigr) > 0$$
(at $k = 1$, $9 - 4\sqrt{2} > 3.34 > 0$, and $3^k/2^{k/2} = (3/\sqrt{2})^k$ is strictly increasing), and
$$r_1(k) \le \frac{6}{7}\cdot 3^k + \frac{2\sqrt{2}}{7} 2^{k/2} < 3^k < 4^k.$$
Hence, for **every** $n \ge 3$ and **every** $k \ge 1$:
$$c(f_{0,n}^k) = \min\bigl(r_1(k), r_2(k)\bigr) = \frac{r_1(k) + r_2(k)}{2} - \frac{|r_1(k) - r_2(k)|}{2}. \tag{5}$$
In particular, $c(f_{0,n}^k) = \frac{6}{7}\cdot 3^k + O(2^{k/2})$, so $c_\infty(f_{0,n}) = \lim_{k\to\infty} c(f_{0,n}^k)^{1/k} = 3$.

*Step 4 (Exact formula for $d(k) := r_1(k) - r_2(k)$ and contradiction).* By (4), the dominant $\frac{6}{7}\cdot 3^k$ term cancels identically in $d(k) := r_1(k) - r_2(k) = w_1(k) - w_2(k)$. Thus $d(k+2) + d(k+1) + 2 d(k) = 0$ for all $k \ge 0$, with initial values $d(0) = 1 - 1 = 0$ and $d(1) = 2 - 3 = -1$. The unique solution is
$$d(k) = -\frac{\mu^k - \bar\mu^k}{\mu - \bar\mu} = -\frac{2}{\sqrt{7}}\, (\sqrt{2})^k \sin(k \theta_A) \qquad \text{for all } k \ge 0.$$
Hence, for all $k \ge 1$,
$$|d(k)| = \frac{2}{\sqrt{7}}\, (\sqrt{2})^k |\sin(k\theta_A)| = r_1(k) + r_2(k) - 2\, c(f_{0,n}^k). \tag{6}$$
Now fix any $q \in \mathbb{Z}_{\ge 1}$ and $r_0 \in \mathbb{Z}_{\ge 0}$, and suppose for contradiction that $\{c(f_{0,n}^{qm + r_0})\}_{m \ge 1}$ eventually satisfies a linear recurrence over $\mathbb{C}$. Since $r_1(k)$ and $r_2(k)$ each satisfy the linear recurrence $\chi_A$, their restrictions to $k = q m + r_0$ also satisfy linear recurrences over $\mathbb{C}$ (namely $\chi_{A^q}$). Because the space of eventually linearly recurrent sequences over $\mathbb{C}$ is a $\mathbb{C}$-vector space, (6) implies that
$$b_m := |d(q m + r_0)| = \frac{2}{\sqrt{7}}\, (\sqrt{2})^{q m + r_0} |\sin((q m + r_0)\theta_A)|$$
eventually satisfies a linear recurrence over $\mathbb{C}$. Since $\theta_A/\pi \notin \mathbb{Q}$, this directly contradicts Lemma 2. $\square$

---

### 3.3 Theorem 2 — Finite Superattracting Dominant Polynomial Germ Counterexample ($n \ge 3$)

Gignac–Ruggiero (2014) paid particular attention to **finite** germs (those satisfying $f^{-1}(O) = \{O\}$ as a germ at the origin, so $f$ is finite-to-one near $O$). Our next theorem shows that OP6 still fails in every dimension $n \ge 3$ even for finite superattracting dominant polynomial germs.

**Theorem 2.**  
*For every integer $n \ge 3$, define the polynomial germ $f_n \in \mathrm{End}(\mathbb{C}^n, O)$ by*
$$f_n(z_1, z_2, z_3, z_4, \dots, z_n) := \bigl(z_2 z_3 + z_1^6,\; z_1^2 z_2 + z_2^6,\; z_2^4 z_3 + z_3^6,\; z_4^4, \dots, z_n^4\bigr).$$
*Then:*
1. *$f_n$ is superattracting ($c(f_n) = 2$), dominant, and **finite** at the origin (explicitly, $f_n^{-1}(O) \cap \{z \in \mathbb{C}^n : \max_i |z_i| < 1\} = \{O\}$);*
2. *$\mathrm{ord}_O(f_{n,i}^k) = (A^k \mathbf{1})_i$ for $i \in \{1, 2, 3\}$ and $\mathrm{ord}_O(f_{n,j}^k) = 4^k$ for $j \ge 4$, for **every** $k \ge 1$; hence $c(f_n^k) = c(f_{0,n}^k)$ for all $k \ge 1$;*
3. *$\{c(f_n^k)\}_{k \ge 1}$ (and every arithmetic-progression subsequence thereof) does not eventually satisfy any linear recurrence over $\mathbb{C}$.*

*Proof.*  
(1) Clearly $c(f_n) = 2 \ge 2$. Evaluating $\mathrm{Jac}(f_n)$ at $z = (1, 1, \dots, 1)$ gives
$$\det\mathrm{Jac}(f_n)(1, \dots, 1) = \det\begin{pmatrix} 6 & 1 & 1 \\ 2 & 7 & 0 \\ 0 & 4 & 7 \end{pmatrix} \cdot 4^{n-3} = 288 \cdot 4^{n-3} \ne 0,$$
so $f_n$ is dominant. To prove finiteness at $O$, suppose $f_n(z) = O$ with $\max_i |z_i| < 1$. Immediately $z_j^4 = 0 \implies z_j = 0$ for $j \ge 4$, and
$$z_2 z_3 + z_1^6 = 0, \qquad z_1^2 z_2 + z_2^6 = 0, \qquad z_2^4 z_3 + z_3^6 = 0.$$
If $z_2 = 0$, the first and third equations give $z_1^6 = z_3^6 = 0$, so $z = O$. If $z_2 \ne 0$, the second equation yields $z_1^2 = -z_2^5$, whence $z_1^6 = -z_2^{15}$. Substituting into the first equation and cancelling $z_2 \ne 0$ gives $z_3 = z_2^{14}$. Substituting into the third equation gives $z_2^{18} + z_2^{84} = z_2^{18}(1 + z_2^{66}) = 0$, so $z_2^{66} = -1$ and $|z_2| = 1$, contradicting $|z_2| < 1$. Thus $f_n^{-1}(O) \cap \{z : \|z\|_\infty < 1\} = \{O\}$.

(2) First observe that for any nonzero polynomials $P, Q \in \mathbb{Z}_{\ge 0}[z_1, z_2, z_3]$ with **nonnegative** coefficients, no cancellation can occur in $P + Q$ or $P \cdot Q$, so
$$\mathrm{ord}_O(P + Q) = \min\bigl(\mathrm{ord}_O(P),\, \mathrm{ord}_O(Q)\bigr), \qquad \mathrm{ord}_O(P \cdot Q) = \mathrm{ord}_O(P) + \mathrm{ord}_O(Q).$$
Next, using the Lyapunov bounds of Theorem 1 Step 3 ($Q_{+1}(w_{i,0}, w_{i,1}) = 8/49$ for $i=1,2$ and $32/49$ for $i=3$), we have $|w_i(k)| \le \frac{2\sqrt{2}}{7} 2^{k/2}$ for $i=1,2$ and $|w_3(k)| \le \frac{4\sqrt{2}}{7} 2^{k/2}$. Therefore, for every $k \ge 1$ and $i \in \{1, 2\}$,
$$6 r_i(k) - r_i(k+1) = \frac{18}{7}\cdot 3^k + 6 w_i(k) - w_i(k+1) \ge \frac{18}{7}\cdot 3^k - \frac{12\sqrt{2} + 4}{7}\cdot 2^{k/2} > 0$$
(at $k = 1$, $54 - (24 + 4\sqrt{2}) > 24 > 0$, and $3^k/2^{k/2}$ increases with $k$), and for $i = 3$,
$$6 r_3(k) - r_3(k+1) = \frac{36}{7}\cdot 3^k + 6 w_3(k) - w_3(k+1) \ge \frac{36}{7}\cdot 3^k - \frac{24\sqrt{2} + 8}{7}\cdot 2^{k/2} > 0.$$

We now prove by induction on $k \ge 1$ that $f_{n,1}^k, f_{n,2}^k, f_{n,3}^k \in \mathbb{Z}_{\ge 0}[z_1, z_2, z_3]$ are nonzero polynomials with nonnegative integer coefficients satisfying $\mathrm{ord}_O(f_{n,i}^k) = r_i(k)$ for $i = 1, 2, 3$.
- *Base case $k = 1$:* $\mathrm{ord}_O(z_2 z_3 + z_1^6) = \min(2, 6) = 2 = r_1(1)$, $\mathrm{ord}_O(z_1^2 z_2 + z_2^6) = \min(3, 6) = 3 = r_2(1)$, and $\mathrm{ord}_O(z_2^4 z_3 + z_3^6) = \min(5, 6) = 5 = r_3(1)$.
- *Inductive step $k \to k+1$:* Writing $f_n^{k+1} = f_n \circ f_n^k$, all coefficients remain nonnegative integers, and by the non-cancellation identities:
  $$\begin{aligned}
  \mathrm{ord}_O(f_{n,1}^{k+1}) &= \min\bigl(r_2(k) + r_3(k),\; 6 r_1(k)\bigr) = \min\bigl(r_1(k+1),\; 6 r_1(k)\bigr) = r_1(k+1), \\
  \mathrm{ord}_O(f_{n,2}^{k+1}) &= \min\bigl(2 r_1(k) + r_2(k),\; 6 r_2(k)\bigr) = \min\bigl(r_2(k+1),\; 6 r_2(k)\bigr) = r_2(k+1), \\
  \mathrm{ord}_O(f_{n,3}^{k+1}) &= \min\bigl(4 r_2(k) + r_3(k),\; 6 r_3(k)\bigr) = \min\bigl(r_3(k+1),\; 6 r_3(k)\bigr) = r_3(k+1).
  \end{aligned}$$
Since $f_{n,j}^k(z) = z_j^{4^k}$ for $j \ge 4$, we obtain $c(f_n^k) = c(f_{0,n}^k)$ for all $k \ge 1$.

(3) Immediate from (2) and Theorem 1(3). $\square$

---

### 3.4 Theorem 3 — Global Projective Degree Disproof & Refutation of Favre–Wulcan (2012, p. 496)

**Theorem 3.**  
*For every integer $n \ge 3$, define the dominant polynomial monomial map $g_n \colon \mathbb{C}^n \to \mathbb{C}^n$ by*
$$g_n(z_1, z_2, z_3, z_4, \dots, z_n) := \bigl(z_1 z_2^2,\; z_2^2 z_3^2,\; z_1 z_3,\; z_4, \dots, z_n\bigr),$$
*whose first $3 \times 3$ exponent block is*
$$B := \begin{pmatrix} 1 & 2 & 0 \\ 0 & 2 & 2 \\ 1 & 0 & 1 \end{pmatrix} \in M_3(\mathbb{Z}_{\ge 0}).$$
*Then:*
1. *$g_n$ is a dominant polynomial monomial map ($\det B = 6 \ne 0$) whose exponent matrix $B_n = B \oplus I_{n-3}$ has strictly dominant simple real Perron eigenvalue $\rho_1 = 3 > \sqrt{2} = |\rho_2| = |\rho_3| \ge 1$ and dynamical degrees satisfying $\lambda_1(g_n) = 3$, $\lambda_2(g_n) = 3\sqrt{2}$, hence $\lambda_1^2 = 9 > 3\sqrt{2} = \lambda_0 \lambda_2$;*
2. *the projective degree sequence $\{\deg_{\mathbb{P}^n}(g_n^k)\}_{k \ge 1}$ does not eventually satisfy any linear recurrence over $\mathbb{C}$ (nor does any arithmetic-progression subsequence thereof).*

*Proof.* Because $B_n \in M_n(\mathbb{Z}_{\ge 0})$ has nonnegative entries and every row sum is $\ge 1$, the homogeneous extension of $g_n^k$ to $\mathbb{P}^n$ has coprime homogeneous coordinates of degree
$$\deg_{\mathbb{P}^n}(g_n^k) = \max_{1 \le i \le n} (B_n^k \mathbf{1})_i = \max\bigl(s_1(k), s_2(k), s_3(k)\bigr)$$
where $s(k) := B^k \mathbf{1}$ (as the coordinates $j \ge 4$ have degree $1 < s_1(k)$ for all $k \ge 1$).

Direct computation gives $\chi_B(t) = t^3 - 4t^2 + 5t - 6 = (t - 3)(t^2 - t + 2)$, with eigenvalues $\rho_1 = 3$ and $\mu_B, \bar\mu_B = \frac{1 \pm i\sqrt{7}}{2} = \sqrt{2}\, e^{\pm i\theta_B}$. By Lemma 3(1) ($p = 1, q = 2$), $\theta_B/\pi \notin \mathbb{Q}$. The first and second dynamical degrees of $g_n$ (the spectral radii of $B_n$ and $\Lambda^2 B_n$ by Favre–Wulcan 2012, Theorem A) are $\lambda_1 = 3$ and $\lambda_2 = 3\sqrt{2}$, so $|\rho_1| > |\rho_2|$ and $\lambda_1^2 > \lambda_0 \lambda_2$.

The right and left Perron eigenvectors of $B$ are $v_B = (2, 2, 1)^T$ and $u_B^T = (1, 2, 2)$, with $u_B^T v_B = 8$ and $u_B^T \mathbf{1} = 5$. Thus $\mathbf{1} = \frac{5}{8} v_B + w_B$ where $w_B(0) = (-\frac{1}{4}, -\frac{1}{4}, \frac{3}{8})^T \in \ker(u_B^T)$ and $w_B(1) = B w_B(0) = (-\frac{3}{4}, \frac{1}{4}, \frac{1}{8})^T$, with $(B^2 - B + 2I) w_B = 0$. Hence
$$s_1(k) = \frac{5}{4}\cdot 3^k + w_{B,1}(k), \qquad s_2(k) = \frac{5}{4}\cdot 3^k + w_{B,2}(k), \qquad s_3(k) = \frac{5}{8}\cdot 3^k + w_{B,3}(k).$$
Applying Lemma 3(2) with $\sigma = -1$:
- For $w_{B,1} - w_{B,3}$ ($y_0 = -5/8, y_1 = -7/8$): $Q_{-1}(-5/8, -7/8) = \frac{200 - 140 + 196}{7 \cdot 64} = \frac{256}{7 \cdot 64} = \frac{4}{7}$, so $|w_{B,1}(k) - w_{B,3}(k)| \le \frac{2}{\sqrt{7}} 2^{k/2}$.
- For $w_{B,2} - w_{B,3}$ ($y_0 = -5/8, y_1 = 1/8$): $Q_{-1}(-5/8, 1/8) = \frac{200 + 20 + 4}{7 \cdot 64} = \frac{224}{7 \cdot 64} = \frac{1}{2}$, so $|w_{B,2}(k) - w_{B,3}(k)| \le \frac{1}{\sqrt{2}} 2^{k/2}$.

For every $k \ge 1$, $\frac{5}{8}\cdot 3^k - \frac{2}{\sqrt{7}}\cdot 2^{k/2} > 0$ (at $k = 1$, $1.875 > 1.069$) and $\frac{5}{8}\cdot 3^k - \frac{1}{\sqrt{2}}\cdot 2^{k/2} > 0$ (at $k = 1$, $1.875 > 1$). Thus $s_3(k) < \min(s_1(k), s_2(k))$ for all $k \ge 1$, giving
$$\deg_{\mathbb{P}^n}(g_n^k) = \max\bigl(s_1(k), s_2(k)\bigr) = \frac{s_1(k) + s_2(k)}{2} + \frac{|d_B(k)|}{2},$$
where $d_B(k) := s_1(k) - s_2(k)$ satisfies $d_B(k+2) - d_B(k+1) + 2 d_B(k) = 0$ with $d_B(0) = 0$, $d_B(1) = 3 - 4 = -1$. Therefore
$$|d_B(k)| = \frac{2}{\sqrt{7}}\, (\sqrt{2})^k |\sin(k\theta_B)| = 2 \deg_{\mathbb{P}^n}(g_n^k) - s_1(k) - s_2(k).$$
By Lemma 2 (with $\theta_B/\pi \notin \mathbb{Q}$), $\{\deg_{\mathbb{P}^n}(g_n^{qm + r_0})\}_{m \ge 1}$ cannot eventually satisfy any linear recurrence over $\mathbb{C}$. $\square$

**Corollary 3.1 (Obstruction to $1$-Stability on Projective Models Dominating $\mathbb{P}^n$).**  
*Even though $g_n$ is a polynomial monomial map—and hence strongly algebraically stable on $(\mathbb{P}^1)^n$ by Jan-Li Lin (`arXiv:1007.0253v2`)—no iterate $g_n^q$ ($q \ge 1$) is $1$-stable on any compact Kähler manifold $X$ admitting a bimeromorphic morphism $\pi \colon X \to \mathbb{P}^n$.*

*Proof.* If $\tilde g := \pi^{-1} \circ g_n^q \circ \pi$ satisfied $(\tilde g^m)^* = (\tilde g^*)^m$ on $H^{1,1}(X, \mathbb{Z})$ for all $m \ge 1$, then by Diller–Favre (2001, Corollary 2.2) / Bedford–Kim (2008, Eq. (1.2)–(1.3)), $\deg_{\mathbb{P}^n}(g_n^{q m}) = \int_X (\tilde g^*)^m(\pi^*\omega) \wedge (\pi^*\omega)^{n-1}$ would satisfy the integral linear recurrence given by the characteristic polynomial of $\tilde g^* | H^{1,1}(X, \mathbb{Z})$, contradicting Theorem 3(2). $\square$

**Corollary 3.2 (Non-Representability of $c(f_n^k)$ by Finite-Dimensional Linear Pullbacks).**  
*For the finite superattracting dominant germ $f_n$ of Theorem 2 and any $q \ge 1$, there exists no finite-dimensional $\mathbb{C}$-vector space $V$, linear operator $\Phi \in \mathrm{End}(V)$, vector $v_0 \in V$, and linear functional $\ell \in V^*$ such that $c(f_n^{q m}) = \ell(\Phi^m v_0)$ for all sufficiently large $m$.*

*Proof.* Any sequence of the form $\ell(\Phi^m v_0)$ satisfies the linear recurrence given by the characteristic polynomial of $\Phi$, contradicting Theorem 2(3). $\square$

---

### 3.5 Theorem 4 — Complete Spectral Classification for Nonsingular $3 \times 3$ Nonnegative Monomial Maps

**Theorem 4.**  
*Let $A \in M_3(\mathbb{Z}_{\ge 0})$ satisfy $\det A \ne 0$, and let $f_A(z) = z^A \in \mathrm{End}(\mathbb{C}^3, O)$. Then:*
1. *The attraction-rate sequence $\{c(f_A^k)\}_{k \ge 1}$ fails to eventually satisfy a linear recurrence over $\mathbb{C}$ **if and only if** $A$ has a non-real conjugate pair of eigenvalues $\mu, \bar\mu = \rho e^{\pm i\theta}$ with $\theta/\pi \notin \mathbb{Q}$ (which automatically forces $A$ to be irreducible, $\det A > 0$, $\lambda := \rho(A) \in \mathbb{Z}_{\ge 2}$, and $\rho^2 \in \mathbb{Z}_{\ge 2}$) and the positive right Perron eigenvector $v = (v_1, v_2, v_3)^T$ of $A$ attains its minimum at exactly two coordinates.*
2. *Dually, the projective degree sequence $\{\deg_{\mathbb{P}^3}(f_A^k)\}_{k \ge 1}$ fails to eventually satisfy a linear recurrence over $\mathbb{C}$ **if and only if** $A$ has a non-real conjugate pair of eigenvalues $\mu, \bar\mu = \rho e^{\pm i\theta}$ with $\theta/\pi \notin \mathbb{Q}$ and the positive right Perron eigenvector $v = (v_1, v_2, v_3)^T$ of $A$ attains its maximum at exactly two coordinates.*
3. *In every complementary case, the sequence eventually satisfies a linear recurrence with **integer** coefficients; in every failure case, the sequence fails to satisfy any linear recurrence over $\mathbb{C}$ even along every arithmetic progression.*

*Proof.* Since $A \in M_3(\mathbb{Z}_{\ge 0})$ with $\det A \ne 0$, every row sum of $A^k$ is $\ge 1$, so $c(f_A^k) = \min_i (A^k \mathbf{1})_i$ and $\deg_{\mathbb{P}^3}(f_A^k) = \max_i (A^k \mathbf{1})_i$ for all $k \ge 1$.

*Case 1: All three eigenvalues of $A$ are real (and nonzero).* Then all three eigenvalues of $A^2$ are strictly positive reals. For each fixed parity $r \in \{0, 1\}$, every row sum $r_i(2m+r) = ((A^2)^m A^r \mathbf{1})_i$ is a real linear combination of $m^s \tau^m$ with $\tau > 0$. Consequently, every pairwise difference $r_i(2m+r) - r_j(2m+r)$ is either identically zero or eventually of constant sign for $m \ge m_0$. Thus both $\min_i r_i(2m+r)$ and $\max_i r_i(2m+r)$ eventually coincide with a single row $r_{i_r}(2m+r)$, which satisfies the integral linear recurrence $\chi_{A^2}(t) \in \mathbb{Z}[t]$ (with coefficients independent of $r$). Interleaving $r = 0, 1$ shows that both $\{c(f_A^k)\}$ and $\{\deg_{\mathbb{P}^3}(f_A^k)\}$ eventually satisfy the integral linear recurrence $\chi_{A^2}(t^2) \in \mathbb{Z}[t]$.

*Case 2: $A$ has one real eigenvalue $\lambda$ and a non-real conjugate pair $\mu, \bar\mu = \rho e^{\pm i\theta}$ ($\rho > 0$, $\sin\theta \ne 0$).*  
First, $A$ must be **irreducible**: if $A$ were reducible, after simultaneous row/column permutation $A$ would be block upper-triangular with diagonal blocks of sizes $(1, 2)$, $(2, 1)$, or $(1, 1, 1)$; however, every $2 \times 2$ nonnegative matrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ has discriminant $(a-d)^2 + 4bc \ge 0$, hence real eigenvalues, contradicting $\mu \notin \mathbb{R}$. By Perron–Frobenius for irreducible nonnegative matrices, $\lambda = \rho(A) \ge \rho > 0$, $\det A = \lambda \rho^2 > 0$, and $A$ has unique (up to scaling) strictly positive right and left Perron eigenvectors $v, u \in \mathbb{R}_{>0}^3$. Since $\lambda, \mu, \bar\mu$ are distinct, $A$ is diagonalizable over $\mathbb{C}$.

- *Subcase 2a: $\theta/\pi \in \mathbb{Q}$.* Choose $q \in \mathbb{Z}_{\ge 1}$ with $e^{i q \theta} = 1$. Then $A^q$ has strictly positive real eigenvalues $\lambda^q, \rho^q, \rho^q$. Repeating the Case 1 argument on each residue class $k = q m + r$ ($0 \le r < q$) shows that both $\{c(f_A^k)\}$ and $\{\deg_{\mathbb{P}^3}(f_A^k)\}$ eventually satisfy the integral linear recurrence $\chi_{A^q}(t^q) \in \mathbb{Z}[t]$. (This automatically covers $\rho = \lambda$, since by Perron–Frobenius any eigenvalue on $|z| = \rho(A)$ has rational argument.)

- *Subcase 2b: $\theta/\pi \notin \mathbb{Q}$ (hence $\rho < \lambda$).* Write the spectral decomposition
  $$A^k \mathbf{1} = \lambda^k \alpha v + \mu^k w + \bar\mu^k \bar w = \lambda^k \alpha v + 2\,\mathrm{Re}(\mu^k w), \qquad \alpha := \frac{u^T \mathbf{1}}{u^T v} > 0, \quad w \in \mathbb{C}^3.$$
  Analyze the multiplicity of the minimum entry of $v$ (the maximum case is completely dual):
  - If $v$ has a *unique* minimum coordinate $v_{i_0} < \min_{j \ne i_0} v_j$, then since $\rho < \lambda$, $r_{i_0}(k) < r_j(k)$ for all $j \ne i_0$ and all sufficiently large $k$, so $c(f_A^k) = r_{i_0}(k)$ eventually satisfies $\chi_A(t) \in \mathbb{Z}[t]$.
  - If *all three* coordinates of $v$ are equal ($v_1 = v_2 = v_3$), then $v$ is a scalar multiple of $\mathbf{1}$, so $A\mathbf{1} = \lambda \mathbf{1}$ and $r_1(k) = r_2(k) = r_3(k) = \lambda^k$ for all $k \ge 0$, which satisfies the order-1 integral recurrence $c_{k+1} = \lambda c_k$ (with $\lambda = (A\mathbf{1})_1 \in \mathbb{Z}_{\ge 1}$).
  - Suppose *exactly two* coordinates of $v$ attain the minimum; without loss of generality, $v_1 = v_2 < v_3$. First, we prove $\lambda \in \mathbb{Z}_{\ge 2}$ and $\rho^2 \in \mathbb{Z}_{\ge 2}$: normalizing $v = (1, 1, \beta)^T$ with $\beta > 1$, the first two rows of $Av = \lambda v$ give $a_{11} + a_{12} + a_{13}\beta = a_{21} + a_{22} + a_{23}\beta = \lambda$. If $a_{13} = a_{23}$, then $a_{11} + a_{12} = a_{21} + a_{22}$, so $(1, -1, 0) A = (a_{11} - a_{21})(1, -1, 0)$ would make $a_{11} - a_{21}$ a real eigenvalue of $A$ distinct from $\lambda$ (as the simple $\lambda$-left eigenspace is spanned by the strictly positive vector $u^T \in \mathbb{R}_{>0}^3$), impossible. Thus $a_{13} \ne a_{23}$, forcing $\beta \in \mathbb{Q}$ and hence $\lambda \in \mathbb{Q}$; since $\lambda$ is a positive algebraic integer with $\lambda > \rho$, $\lambda \in \mathbb{Z}$ and $\chi_A(t) = (t - \lambda)(t^2 - pt + q)$ with $p, q \in \mathbb{Z}$, $q = \rho^2 \ge 1$, $p^2 < 4q$. By Lemma 3(1) and $\theta/\pi \notin \mathbb{Q}$, $p^2 \notin \{0, q, 2q, 3q\}$, which forces $q \ge 2$ (as $q = 1, p^2 < 4 \implies p^2 \in \{0, 1\}$) and $\lambda > \sqrt{q} > 1 \implies \lambda \in \mathbb{Z}_{\ge 2}$.

    Next, we prove $w_1 \ne w_2$: if $w_1 = w_2$, then since $v_1 = v_2$ we would have $(e_1 - e_2)^T A^k \mathbf{1} = 0$ for all $k \ge 0$. However, the cyclic subspace $W := \mathrm{span}_{\mathbb{R}}\{\mathbf{1}, A\mathbf{1}, A^2\mathbf{1}\}$ is $A$-invariant; the only proper $A$-invariant subspaces of $\mathbb{R}^3$ are $\{0\}$, $\mathbb{R} v$, and $\ker(u^T)$. We have $\mathbf{1} \ne 0$, $\mathbf{1} \notin \mathbb{R}v$ (since $v_1 = v_2 \ne v_3$), and $\mathbf{1} \notin \ker(u^T)$ (since $u^T \mathbf{1} > 0$). Thus $W = \mathbb{R}^3$, forcing $(e_1 - e_2)^T = 0$, a contradiction.

    Finally, since $v_3 > v_1 = v_2$ and $\rho < \lambda$, we have $r_3(k) > \max(r_1(k), r_2(k))$ for all $k \ge k_1$, so for all $k \ge k_1$,
    $$c(f_A^k) = \frac{r_1(k) + r_2(k)}{2} - \frac{|r_1(k) - r_2(k)|}{2},$$
    where $r_1(k) - r_2(k) = 2\,\mathrm{Re}((w_1 - w_2)\mu^k) = R \rho^k \sin(k\theta + \psi)$ with $R := 2|w_1 - w_2| > 0$. By Lemma 2, $\{c(f_A^{qm+r_0})\}_{m \ge 1}$ cannot eventually satisfy any linear recurrence over $\mathbb{C}$ for any $q \ge 1, r_0 \ge 0$. $\square$

---

## 4. Lean 4 + Mathlib4 Formalization Blueprint

Because our proof eliminates the $p$-adic Skolem–Mahler–Lech theorem completely—replacing it with elementary Cesàro averaging, the exact Fourier series of $|\sin t|$, and the Pigeonhole Principle—the entire resolution of `ARXM-30050` OP6 is directly formalizable in Lean 4 + Mathlib4 with **zero external axioms and zero sorries**.

### Module Structure & Mathlib4 Imports

1. **`AbateOP6/MatrixSpec.lean`**  
   *Imports:* `Mathlib.Data.Matrix.Basic`, `Mathlib.LinearAlgebra.Matrix.Charpoly.Basic`, `Mathlib.Data.Rat.Defs`, `Mathlib.Data.Real.Sqrt`, `Mathlib.RingTheory.Algebraic.Integral`.  
   *Targets:*
   - Define `A : Matrix (Fin 3) (Fin 3) ℤ := ![![0, 1, 1], ![2, 1, 0], ![0, 4, 1]]` and `B : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 2, 0], ![0, 2, 2], ![1, 0, 1]]`.
   - `theorem det_A : A.det = 6 := by decide` and `theorem charpoly_A : A.charpoly = (X - C 3) * (X^2 + X + C 2)`.
   - `theorem lyapunov_A (y : ℕ → ℝ) (hy : ∀ k, y (k+2) + y (k+1) + 2 * y k = 0) : ∀ k, (y k)^2 ≤ ((8 * (y 0)^2 + 4 * y 0 * y 1 + 4 * (y 1)^2) / 7) * (2 : ℝ)^k` (proved by `induction k` and `nlinarith`).
   - `theorem r3_gt_max (k : ℕ) (hk : 1 ≤ k) : rA k 2 > max (rA k 0) (rA k 1)` and `theorem six_mul_gt_next (k : ℕ) (hk : 1 ≤ k) (i : Fin 3) : 6 * rA k i > rA (k+1) i` (from `lyapunov_A` + `nlinarith`).
   - `theorem thetaA_irrational : Irrational (thetaA / Real.pi)` (via `IsIntegral ℤ ζ → (ζ + ζ⁻¹) ∈ ℤ` using `minpoly` of `ζ = (-3 - I * √7)/4` having coefficient `3/2 ∉ ℤ`).

2. **`AbateOP6/NonRecurrence.lean`**  
   *Imports:* `Mathlib.Analysis.Fourier.AddCircle`, `Mathlib.Analysis.SpecificLimits.Basic`, `Mathlib.Topology.Algebra.InfiniteSum.Basic`, `Mathlib.Data.Fintype.Pigeonhole`.  
   *Targets:*
   - `lemma cesaro_geom_tendsto_zero {z : ℂ} (hz1 : ‖z‖ = 1) (hz : z ≠ 1) : Filter.Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, z ^ m) Filter.atTop (nhds 0)` (via `geom_sum_eq`).
   - `lemma bounded_exp_poly_reduction` (Lemma 1: 20-line proof directly using `cesaro_geom_tendsto_zero`).
   - `lemma fourier_abs_sin (t : ℝ) : HasSum (fun r : ℤ => ((-2 : ℂ) / (Real.pi * (4 * (r : ℂ)^2 - 1))) * Complex.exp (2 * r * t * Complex.I)) |Real.sin t|` (using Mathlib4's `hasSum_fourier_series_of_summable` + exact interval integral of `sin t * cos (2 r t)`).
   - `theorem abs_sin_not_linear_recurrent` (Lemma 2: `Finset.exists_ne_map_eq_of_card_lt` / Pigeonhole on `r ∈ Finset.range (s + 1)` vs `J₁`, comparing Cesàro limits `c_{2r*} ≠ 0` and `0`).

3. **`AbateOP6/MainTheorems.lean`**  
   *Imports:* `AbateOP6.MatrixSpec`, `AbateOP6.NonRecurrence`, `Mathlib.RingTheory.MvPolynomial.Basic`.  
   *Targets:*
   - Define `ord_mv (P : MvPolynomial (Fin n) ℂ) : ℕ` (minimum total degree of support monomials) and `c_order (f : Fin n → MvPolynomial (Fin n) ℂ) : ℕ`.
   - `theorem abate_OP6_disproved (n : ℕ) (hn : 3 ≤ n) : ∃ f : Fin n → MvPolynomial (Fin n) ℂ, IsSuperattracting f ∧ IsDominant f ∧ IsFiniteAtOrigin f ∧ ∀ (q r₀ : ℕ), 1 ≤ q → ¬ EventuallyLinearRecurrent ℂ (fun m => (c_order (iter f (q * m + r₀)) : ℂ))` (Theorem 1 + Theorem 2).
   - `theorem favre_wulcan_deg_disproved (n : ℕ) (hn : 3 ≤ n) : ...` (Theorem 3).
   - `theorem classification_3x3_nonneg (A : Matrix (Fin 3) (Fin 3) ℕ) (hdet : (A.map Nat.cast : Matrix _ _ ℤ).det ≠ 0) : ...` (Theorem 4).

---

## 6. Verification Summary

`verify.py` (standalone Python 3 stdlib-only, passes `python -O -W error` with exit code `0`) independently verifies:
- Exact determinants, Cayley–Hamilton identities, Perron eigenvectors, residual vectors, and exact rational Lyapunov invariants $Q_A, Q_B$ for $A$ and $B$.
- Exact non-integrality of $\zeta = \mu/\bar\mu$ and non-vanishing of $\zeta^m - 1$ over $\mathbb{Q}(\sqrt{-7})$ for $m = 1 \dots 200$.
- Direct multivariate polynomial expansion of the finite germ $f(z_1, z_2, z_3) = (z_2 z_3 + z_1^6, z_1^2 z_2 + z_2^6, z_2^4 z_3 + z_3^6)$ through $k = 4$, plus root-isolation check on all 132 nontrivial roots of $f = O$.
- Exact full Hankel rank over $\mathbb{Q}$ (exact `Fraction` up to $L = 12$; exact mod $10^9 + 7$ up to $L = 25$) for both $c(f^k)$ and $\deg_{\mathbb{P}^3}(g^k)$ (unshifted and shifted).
- Convergence of the Fourier–Cesàro averages of $|\sin((qm+r_0)\theta)|$ to $-\frac{2}{\pi(4r^2-1)}$ across multiple progressions $(q, r_0)$ and harmonics $r = 0, 1, 2, 3$.
- Exhaustive verification of Theorem 4's structural claims across all 3,726 nonsingular matrices with non-real eigenvalues in $\{0, 1, 2\}^{3 \times 3}$ (100% irreducible, $\det > 0$, and 100% of tied-Perron irrational-angle examples having integer $\lambda \ge 2$ and $q \ge 2$).


## Method, Formal Verification, Limitations, and Reproduction

- **Method and formal proof (`Solution.lean`):** Machine-checked Lean 4 / Mathlib formalization (`artifacts/s66lem-abate-op6-nonrecurrent-attraction-rate-dim-ge-3/Solution.lean`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).
- **Scope and limitations:** Every formalized theorem in `Solution.lean` is checked without `sorry`, `admit`, or custom axioms; any surrounding context or numerical checks are documented above and in `verify.py`.
- **Reproduction:** Run `python tools/lean_check.py submissions/solutions/ARXM-30050/artifacts/s66lem-abate-op6-nonrecurrent-attraction-rate-dim-ge-3/Solution.lean` (and `python -O -W error submissions/solutions/ARXM-30050/artifacts/s66lem-abate-op6-nonrecurrent-attraction-rate-dim-ge-3/verify.py`).

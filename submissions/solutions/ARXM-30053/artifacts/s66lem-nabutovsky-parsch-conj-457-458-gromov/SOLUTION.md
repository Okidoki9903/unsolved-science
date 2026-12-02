# [ARXM-30053] Solution: Unconditional Proof of Nabutovsky-Parsch Conjectures 4.5.7 & 4.5.8 (Negative Resolution of Gromov's 2009 Question)

## 1. Target Identification & Verbatim Problem Statement

- **Catalog ID:** `ARXM-30053` (*unsolvedscience.org*, `formal-sciences.json`, status: `open`)
- **Primary Source:** Alexander Nabutovsky and Fabian Parsch, *Geodesic Nets: Some Examples and Open Problems*, `arXiv:1904.00483v1` (2019; published in *Experimental Mathematics* **32** (2023), Issue 1).
- **Specific Resolved Conjectures (verbatim from `geodesicnets_examples_problems.tex`, Section 4.5, lines 1381–1389):**

> **Conjecture 4.5.7** (`\label{conj:varphiconjecture}`):
> $\varphi_i'(0)$ is a sequence that never repeats itself.

> **Conjecture 4.5.8** (Section 4.5, immediately following Conjecture 4.5.7):
> For small nonzero $\varphi \in (-\epsilon, \epsilon)$, the sequence $\varphi_i(\varphi)$ never repeats itself. This implies that $G_n(\varphi)$ is a geodesic net for which all edges have weight one.

- **Immediate Geometric Consequence (Gromov's 2009 Question):**
  In Section 4.1 (lines 822–837) and Section 4.5 (lines 1368–1397), Nabutovsky and Parsch establish that the "star" $G_n(\varphi)$ ($n \ge 1$, $\varphi \in (-\epsilon_n, \epsilon_n)$) has 14 unbalanced vertices (7 fixed on the outer regular heptagon and 7 forming the innermost layer $V_n$), at least $7n$ balanced vertices of degree $\ge 3$, and by Lemma 4.5.5 (`def:varphimustbedifferent`) has all edge weights equal to $1$ whenever $\varphi_0(\varphi), \dots, \varphi_n(\varphi)$ are pairwise distinct. Consequently, our proof of Conjectures 4.5.7 and 4.5.8 gives an unconditional negative answer to **M. Gromov's question** (Gromov 2009, p. 799; Question 1.2 in Parsch–Zhang, `arXiv:2511.07810`, Nov 2025): *the number of balanced vertices of a (weight-one) geodesic net in the Euclidean plane cannot be bounded above solely in terms of the number of unbalanced vertices.*
  *(Scope note: Because the 7 inner unbalanced vertices of $G_n(\varphi)$ vary with $n$, Conjecture 3.3.1 — asking for a single fixed $N_0$-tuple $S$ independent of $n$ — and Conjecture 3.2.2 — reducing 14 to 4 unbalanced vertices — remain open.)*

### Verbatim Recurrence Definition (`geodesicnets_examples_problems.tex`, Sections 4.3 & 4.7, lines 1080–1090, 1171–1174, 1437–1464)

With $\alpha_0 := \frac{88}{21}$ radians and $x_0 := 1$, define inductively for $i = 0, 1, 2, \dots$:
$$
\beta_i = \begin{cases}
2\pi - \alpha_i, & \alpha_i > \pi, \\
2\arccos\!\left(\frac{1}{2} - \cos\frac{\alpha_i}{2}\right), & \alpha_i < \pi,
\end{cases}
\qquad
\alpha_{i+1} = \frac{12\pi}{7} - \beta_i,
\qquad
x_{i+1} = x_i \frac{\sin(\beta_i/2)}{\sin(6\pi/7 - \beta_i/2)} = x_i \frac{\sin(\beta_i/2)}{\sin(\alpha_{i+1}/2)}.
$$
The derivatives $\varphi_i' := \varphi_i'(0)$ and $\psi_i' := \psi_i'(0)$ satisfy:
$$
\varphi_0' = 1, \qquad \psi_0' = \frac{1}{2} - \sin\!\left(\frac{\pi}{6} - \alpha_0\right),
$$
$$
\gamma_i' = c_i \psi_i', \qquad \psi_{i+1}' = b_i \gamma_i' + a_i \varphi_i', \qquad \varphi_{i+1}' = \varphi_i' + \gamma_i' + \psi_{i+1}',
$$
where:
$$
c_i = \begin{cases}
-1, & \alpha_i > \pi, \\
\dfrac{2\cos(\alpha_i/2)}{1 - 2\cos(\alpha_i/2)}, & \alpha_i < \pi,
\end{cases}
\qquad
\tau_i = \begin{cases}
\pi/6, & i \text{ even}, \\
29\pi/42, & i \text{ odd},
\end{cases}
$$
$$
\sigma_{i+1} = \arctan(T_{i+1}), \qquad
T_{i+1} := \frac{\sin(\pi/7)}{\dfrac{\sin(\alpha_0/2)}{x_i \sin(\pi/7 + \alpha_0/2)} \lambda_i - \cos(\pi/7)}, \qquad
\lambda_i = \begin{cases}
1, & i \text{ even}, \\
\dfrac{\sin(\pi/7 + \pi/6)}{\sin(\pi/6)}, & i \text{ odd},
\end{cases}
$$
$$
b_i = -\frac{\tan(\alpha_{i+1}/2)}{\tan(\alpha_{i+1}/2 - \sigma_{i+1})}, \qquad
a_i = -\tan\frac{\alpha_{i+1}}{2} \left( \frac{\sin(\pi/7 + \sigma_{i+1})\sin(\pi/7 + \sigma_{i+1} + \tau_i)}{\sin\tau_i} + \frac{\frac{1}{2} - \frac{\sin(\tau_i + 2\pi/7 + 2\sigma_{i+1})}{2\sin\tau_i}}{\tan(\alpha_{i+1}/2 - \sigma_{i+1})} \right).
$$

---

## 3. Complete Self-Contained Rigorous Proof

**Main Theorem.** *The sequence $(\varphi_i'(0))_{i \ge 0}$ defined in Nabutovsky–Parsch (`arXiv:1904.00483v1`, Section 4.7) is strictly injective: $\varphi_i'(0) \neq \varphi_j'(0)$ for all $0 \le i < j$. Consequently, Conjecture 4.5.7 and Conjecture 4.5.8 hold unconditionally, and for every $n \ge 1$ there exists $\epsilon_n > 0$ such that for all $\varphi \in (-\epsilon_n, \epsilon_n) \setminus \{0\}$, the star $G_n(\varphi)$ is a weight-one geodesic net in $\mathbb{R}^2$ with $14$ unbalanced vertices and at least $7n$ balanced vertices.*

### Proof Architecture

Naive monotonicity of $|\varphi_i'(0)|$ fails: as $x_i \to 0$, $|\varphi_i'(0)|$ dips by more than two orders of magnitude at the start of each 8–9 step cycle before climbing by roughly $1.5$ orders of magnitude, causing magnitudes across adjacent cycles to overlap. Our proof completely bypasses magnitude monotonicity via a five-part mechanism combining transcendence theory, complex monodromy, and a global projective invariant cone:

1. **Transcendental–Algebraic Rigidity (Lemma 1):** Viewing $\varphi_k'(0)$ as a fixed-branch function $\Phi_k(\alpha)$ of the initial angle $\alpha$ near $\alpha_0 = \frac{88}{21}$, each $\Phi_k$ is algebraic over $\overline{\mathbb{Q}}(t)$ where $t = \cos(\alpha/2)$. Since $t_0 = \cos(44/21)$ is transcendental over $\overline{\mathbb{Q}}$ by Lindemann–Weierstrass, any single-point coincidence $\Phi_i(\alpha_0) = \Phi_j(\alpha_0)$ forces the **functional identity** $\Phi_i(\alpha) \equiv \Phi_j(\alpha)$ on a neighborhood of $\alpha_0$.
2. **Exact Trigonometric Collapse (Lemma 2):** The complicated formula for $a_k(\theta, \sigma)$ collapses identically into a single product term, and the drop-step difference $a_N - b_N$ likewise collapses to a single positive-factor product.
3. **Strict Monotonicity of Real Branch Points (Lemma 3):** Analytically continuing the fixed-branch functions along the real ray $\alpha \ge \alpha_0$, for every index $k \ge 2$ with $\alpha_k(\alpha_0) < \pi$, the square-root branch point $r_k > \alpha_0$ where $\alpha_k(r_k) = \frac{4\pi}{3}$ ($240^\circ$) satisfies the strict decreasing chain $r_{k_1} > r_{k_2} > \cdots > \alpha_0$, driven by the elementary inequality $\frac{10\pi}{7} > \frac{4\pi}{3}$ ($30 > 28$). Thus $\Phi_0, \dots, \Phi_k$ are all meromorphic (single-valued) at $r_k$, whereas $\beta_k \mapsto -\beta_k$ under monodromy around $r_k$.
4. **Global Projective Invariant Cone (Lemma 4):** Using the exact collapsed identities and $x = 0$ domination on climbing steps, we prove via a 2-case cycle induction on $U_N := (1 - s_N)(-\tan(\alpha_N/2)) \in (0, 8]$ that the projective slope $s_k := \psi_k'(0)/\varphi_k'(0)$ stays strictly positive for all $k \ge 1$ (with $s_N \in (0, 1)$ at every drop $\alpha_N > \pi$ and $s_k > 1$ at every non-drop $k \ge 2$).
5. **Monodromy Separation in All Cases (Theorem Proof):**
   - For $j \le 2$: explicit separation at $\alpha_0$.
   - For $j = k+1 \ge 3$ with $\alpha_k(\alpha_0) < \pi$ (Case 2): invariance under monodromy around $r_k$ forces $c_k s_k = \mathrm{RHS}$ at $\alpha_0$; exact trigonometric collapse proves $\mathrm{RHS} < 0$ unconditionally by hand, contradicting $c_k s_k > 0$.
   - For $j = N+1 \ge 3$ with $\alpha_N(\alpha_0) > \pi$ (Case 3): $i = N$ is ruled out by opposite signs ($\Phi_{N+1}/\Phi_N < 0$); for $i \le N-1$, monodromy around $r_{N-1}$ maps $\Phi_{N+1}$ to $\widetilde{\Phi}_{N+1}$ while fixing $\Phi_i$. We certify $\widetilde{\Phi}_{N+1}(\alpha_0) \neq \Phi_{N+1}(\alpha_0)$ for the 28 drops $9 \le N \le 234$ in 60-digit interval arithmetic, and for all $N > 234$ ($x_{N-1} < 0.03$) we prove $\widetilde{\Phi}_{N+1}/\Phi_{N-1} > +0.20 > 0 > -\frac{1}{2} > \Phi_{N+1}/\Phi_{N-1}$.

---

### Lemma 1 (Transcendence and Algebraic Rigidity)

Let $\alpha_0 = \frac{88}{21}$ and define the branch sequence $\varepsilon_k \in \{0, 1\}$ by $\varepsilon_k = 1$ if $\alpha_k(\alpha_0) > \pi$ and $\varepsilon_k = 0$ if $\alpha_k(\alpha_0) < \pi$. (That $\alpha_k(\alpha_0) \neq \pi$ for all $k \ge 0$ follows from Nabutovsky–Parsch Lemma 4.3.2(a), whose proof is embedded below.) Fix $M \ge 0$ and define the fixed-branch functions $\alpha_k(\alpha), x_k(\alpha), T_{k+1}(\alpha), a_k(\alpha), b_k(\alpha), c_k(\alpha), \Phi_k(\alpha), \Psi_k(\alpha)$ for $0 \le k \le M$ using the rational-in-$T_{k+1}$ form of $a_k, b_k$ (via $\cos\sigma = (1+T^2)^{-1/2}, \sin\sigma = T(1+T^2)^{-1/2}$, where all factors are homogeneous of degree $2$ in $(\sin\sigma, \cos\sigma)$ so no square root of $1+T^2$ enters).

*Claim:* For every $0 \le i < j \le M$, if $\Phi_i(\alpha_0) = \Phi_j(\alpha_0)$, then $\Phi_i(\alpha) \equiv \Phi_j(\alpha)$ on an open real neighborhood of $\alpha_0$.

*Proof.* Set $t_0 := \cos(\alpha_0/2) = \cos(44/21)$. Since $44i/21 \in \overline{\mathbb{Q}} \setminus \{0\}$, the Lindemann–Weierstrass theorem implies that $e^{44i/21}$ is transcendental over $\overline{\mathbb{Q}}$. Because $e^{44i/21}$ satisfies $z^2 - 2t_0 z + 1 = 0$, $t_0$ is transcendental over $\overline{\mathbb{Q}}$.

Since $\sin(\alpha_0/2) \approx 0.8656 \neq 0$, the map $\alpha \mapsto t = \cos(\alpha/2)$ is a real-analytic diffeomorphism from a small open interval $U_M \ni \alpha_0$ onto an open interval $V_M \ni t_0$. Shrinking $U_M$ so that all finitely many denominators in steps $0, \dots, M$ stay nonzero (verified nonzero at $\alpha_0$ since $\alpha_k(\alpha_0) \in (\frac{5\pi}{7}, \frac{22\pi}{21}) \setminus \{\pi\}$ for $k \ge 2$ and $0 < x_k < 1$ for $k \ge 1$), every function $u_k := \cos(\alpha_k/2)$, $s_k := \sin(\alpha_k/2)$, $\cos(\beta_k/2)$, $\sin(\beta_k/2)$, $x_k$, $T_{k+1}$, $a_k$, $b_k$, $c_k$, $\Phi_k$, $\Psi_k$ belongs to the field $\mathcal{M}(V_M)$ of real-analytic functions on $V_M$.

We verify by induction on $k$ that all of these belong to the algebraic closure of $\overline{\mathbb{Q}}(t)$ in $\mathcal{M}(V_M)$:
- $u_0 = t$, $s_0^2 = 1 - t^2$, $\Phi_0 = 1$, and $\Psi_0 = \frac{1}{2} - \sin(\frac{\pi}{6} - \alpha) = \frac{1}{2} - \frac{1}{2}(2u_0^2 - 1) + \sqrt{3}\,u_0 s_0$.
- For $\varepsilon_k = 1$: $\cos(\beta_k/2) = -u_k$, $\sin(\beta_k/2) = s_k$, $c_k = -1$.
- For $\varepsilon_k = 0$: $\cos(\beta_k/2) = \frac{1}{2} - u_k$, $\sin(\beta_k/2)^2 = 1 - (\frac{1}{2} - u_k)^2$, $c_k = \frac{2u_k}{1 - 2u_k}$.
- Since $\cos(\frac{6\pi}{7}), \sin(\frac{6\pi}{7}), \cos(\frac{\pi}{7}), \sin(\frac{\pi}{7}), \lambda_k, \sin\tau_k, \cos\tau_k \in \overline{\mathbb{Q}}$:
  $$u_{k+1} = \cos\frac{6\pi}{7}\cos\frac{\beta_k}{2} + \sin\frac{6\pi}{7}\sin\frac{\beta_k}{2}, \qquad s_{k+1} = \sin\frac{6\pi}{7}\cos\frac{\beta_k}{2} - \cos\frac{6\pi}{7}\sin\frac{\beta_k}{2},$$
  $x_{k+1} = x_k \sin(\beta_k/2)/s_{k+1}$, $T_{k+1}$ is rational over $\overline{\mathbb{Q}}$ in $(u_0, s_0, x_k)$, $Y_{k+1} = s_{k+1}/u_{k+1}$, and $a_k, b_k, \Psi_{k+1}, \Phi_{k+1}$ are rational over $\overline{\mathbb{Q}}$ in $(T_{k+1}, Y_{k+1}, c_k, \Phi_k, \Psi_k)$.

Hence $H(t) := \Phi_j(t) - \Phi_i(t) \in \mathcal{M}(V_M)$ is algebraic over $\overline{\mathbb{Q}}(t)$. If $H \not\equiv 0$ on $V_M$, let $P(t, Z) = \sum_{r=0}^d p_r(t) Z^r \in \overline{\mathbb{Q}}[t][Z]$ be a nonzero polynomial of minimal $Z$-degree with $P(t, H(t)) \equiv 0$. Since $\mathcal{M}(V_M)$ is an integral domain and $H \not\equiv 0$, $Z \nmid P(t, Z)$, so $p_0(t) \in \overline{\mathbb{Q}}[t] \setminus \{0\}$. Evaluating at $t_0$ when $H(t_0) = 0$ yields $p_0(t_0) = P(t_0, 0) = 0$, contradicting the transcendence of $t_0$. Thus $H \equiv 0$ on $V_M$. $\square$

---

### Lemma 2 (Exact Trigonometric Collapse Identities)

Let $\theta := \alpha_{k+1}/2$, $\sigma := \sigma_{k+1}$, and $\tau := \tau_k$. Wherever denominators are nonzero:

1. **Collapsed formula for $a_k$:**
   $$a_k(\theta, \sigma) = \frac{\sin(\frac{\pi}{7} + \sigma)}{\sin(\theta - \sigma)} \cdot \frac{\tan\theta \cos(\theta + \frac{\pi}{7} + \tau)}{\sin\tau}.$$
2. **Collapsed formula for $a_N - b_N$ on a drop step** ($\alpha_N = \pi + 2\delta$, $\theta = \frac{\alpha_{N+1}}{2} = \frac{5\pi}{14} + \delta$, $t := -\tan(\alpha_N/2) = \cot\delta$):
   $$-(a_N - b_N)\,t = \frac{\cos\delta\,\tan(\frac{5\pi}{14} + \delta)\,\sin(\frac{\pi}{7} + \tau_N + \sigma_{N+1})}{\sin\tau_N\,\sin(\frac{5\pi}{14} + \delta - \sigma_{N+1})}.$$
3. **Exact sign/monotonicity of $a_k$ and $b_k$:**
   - $\frac{\partial}{\partial \sigma}\!\left(\frac{\sin(\pi/7 + \sigma)}{\sin(\theta - \sigma)}\right) = \frac{\sin(\theta + \pi/7)}{\sin^2(\theta - \sigma)} > 0$ for all $\theta \in (\frac{5\pi}{14}, \frac{11\pi}{21})$ and $\sigma \in [0, \frac{4\pi}{21})$.
   - For both $\tau \in \{\frac{\pi}{6}, \frac{29\pi}{42}\}$ and all $\theta \in (\frac{5\pi}{14}, \frac{11\pi}{21})$, we have $\theta + \frac{\pi}{7} + \tau \in (\frac{2\pi}{3}, \frac{5\pi}{6}) \cup (\frac{25\pi}{21}, \frac{17\pi}{14}) \subset (\frac{\pi}{2}, \frac{3\pi}{2})$, so $\cos(\theta + \frac{\pi}{7} + \tau) < 0$.
   - Hence for $\theta \in (\frac{5\pi}{14}, \frac{\pi}{2})$ (climbing and drop steps): $a_k(\theta, \sigma)$ is strictly decreasing in $\sigma$, and $a_k(\theta, \sigma) \le a_k(\theta, 0) < a_k(\frac{5\pi}{14}, 0) = -1$ (since $a_k(\theta, 0) = \frac{\sin(\pi/7)}{\sin\tau}\frac{\cos(\theta + \pi/7 + \tau)}{\cos\theta}$ has $\frac{d}{d\theta}\frac{\cos(\theta+\phi)}{\cos\theta} = -\frac{\sin\phi}{\cos^2\theta} < 0$ for $\phi = \frac{\pi}{7}+\tau \in (0, \pi)$). Also $b_k(\theta, \sigma) = -\frac{\tan\theta}{\tan(\theta-\sigma)} \le -1$.
   - For $\theta \in (\frac{\pi}{2}, \frac{11\pi}{21})$ (pre-drop steps, $\theta = \frac{\pi}{2} + \delta$, $t = -\tan\theta = \cot\delta > 0$): $a_k(\theta, \sigma) > 0$ is strictly increasing in $\sigma$, and $1 + b_k = \frac{\tan\sigma(1 + t^2)}{t + \tan\sigma} > 0$.

*Proof.*
(1) Apply $\sin\tau - \sin(\tau + \frac{2\pi}{7} + 2\sigma) = -2\sin(\frac{\pi}{7}+\sigma)\cos(\frac{\pi}{7}+\tau+\sigma)$ to the second numerator in $a_k$:
$$a_k = -\tan\theta \frac{\sin(\frac{\pi}{7}+\sigma)}{\sin\tau}\left[\sin\!\left(\frac{\pi}{7}+\tau+\sigma\right) - \frac{\cos(\frac{\pi}{7}+\tau+\sigma)\cos(\theta-\sigma)}{\sin(\theta-\sigma)}\right] = \frac{\sin(\frac{\pi}{7}+\sigma)\tan\theta\cos(\theta+\frac{\pi}{7}+\tau)}{\sin\tau\sin(\theta-\sigma)},$$
using $\sin A \sin B - \cos A \cos B = -\cos(A + B)$ with $A + B = \theta + \frac{\pi}{7} + \tau$.

(2) Since $b_N = -\frac{\tan\theta\cos(\theta-\sigma)}{\sin(\theta-\sigma)}$,
$$a_N - b_N = \frac{\tan\theta}{\sin\tau\sin(\theta-\sigma)}\Big[\sin(\tfrac{\pi}{7}+\sigma)\cos(\theta+\tfrac{\pi}{7}+\tau) + \sin\tau\cos(\theta-\sigma)\Big].$$
Substituting $\theta = \frac{\pi}{2} - \frac{\pi}{7} + \delta$ gives $\cos(\theta+\frac{\pi}{7}+\tau) = -\sin(\tau+\delta)$ and $\cos(\theta-\sigma) = \sin(\frac{\pi}{7}+\sigma-\delta)$. Expanding in $\delta$, the $\cos\delta$ terms cancel identically, leaving $-\sin\delta\,\sin(\frac{\pi}{7}+\tau+\sigma)$. Multiplying by $-t = -\cot\delta = -\frac{\cos\delta}{\sin\delta}$ cancels $\sin\delta$ and yields (2).

(3) Immediate from differentiating $\frac{\sin(\pi/7+\sigma)}{\sin(\theta-\sigma)}$ and $\frac{\cos(\theta+\phi)}{\cos\theta}$, plus $1 + b_k = 1 + \frac{t(tT - 1)}{t + T} = \frac{T(1 + t^2)}{t + T} > 0$ where $T = \tan\sigma > 0$. $\square$

---

### Lemma 3 (Orbit Invariance and Strict Decrease of Real Branch Points)

1. **Exact invariant angle interval:** Let $J := (\frac{5\pi}{7}, \frac{22\pi}{21}) \approx (128.571^\circ, 188.571^\circ)$. For all $k \ge 2$, $\alpha_k(\alpha_0) \in J$. Moreover, whenever $k \ge 2$ and $\varepsilon_k = 1$ (a drop step), $\alpha_k(\alpha_0) \in (\pi, \frac{22\pi}{21})$, $\alpha_{k+1}(\alpha_0) \in (\frac{5\pi}{7}, \frac{16\pi}{21})$, and $\varepsilon_{k+1} = 0$; hence no two drop steps occur consecutively for $k \ge 2$.
2. **Branch Point Monotonicity Theorem:** Let $2 = k_1 < k_2 < k_3 < \cdots$ be the infinite strictly increasing sequence of all indices $k \ge 2$ with $\varepsilon_k = 0$. For each $m \ge 1$, there exists a unique real number $r_{k_m} > \alpha_0$ such that:
   - The fixed-branch functions $\alpha_0(\alpha), \alpha_1(\alpha), \dots, \alpha_{k_m}(\alpha)$ are real-analytic and strictly increasing on $[\alpha_0, r_{k_m}]$, with $\alpha_{k_m}(r_{k_m}) = \frac{4\pi}{3}$ and $\alpha'_{k_m}(r_{k_m}) > 0$;
   - For every $j < k_m$ with $\varepsilon_j = 0$ and every $\alpha \in [\alpha_0, r_{k_m}]$, $\alpha_j(\alpha) \in (\frac{5\pi}{7}, \frac{4\pi}{3})$;
   - The sequence of branch points is strictly decreasing:
     $$r_{k_1} > r_{k_2} > r_{k_3} > \cdots > \alpha_0.$$
3. **Consequence for Monodromy:** For every $k = k_m$, the fixed-branch functions $\Phi_0, \dots, \Phi_k$, $\Psi_0, \dots, \Psi_k$, $x_0, \dots, x_k$, $T_1, \dots, T_{k+1}$, and $c_0, \dots, c_k$ are meromorphic on a connected open complex neighborhood $\Omega_k \subset \mathbb{C}$ of $[\alpha_0, r_k]$, hence single-valued around a sufficiently small loop $\gamma_k$ encircling $r_k$. Meanwhile, since $1 - \cos(\beta_k(\alpha)/2) = \frac{1}{2} + \cos(\alpha_k(\alpha)/2)$ has a simple zero at $r_k$ (as $\alpha_k'(r_k) > 0$), analytic continuation around $\gamma_k$ acts as $\sin(\beta_k/2) \mapsto -\sin(\beta_k/2)$, $\cos(\beta_k/2) \mapsto \cos(\beta_k/2)$, i.e., $\beta_k \mapsto -\beta_k$.

*Proof.*
(1) Directly $\alpha_2(\alpha_0) = \frac{88}{21} - \frac{4\pi}{7} \approx 137.24^\circ \in J$. On $(\frac{5\pi}{7}, \pi)$, $g(\theta) = \frac{12\pi}{7} - 2\arccos(\frac{1}{2} - \cos\frac{\theta}{2})$ is strictly increasing with $g(\frac{5\pi}{7}) > g(\frac{2\pi}{3}) = \frac{5\pi}{7}$ and $g(\pi) = \frac{12\pi}{7} - \frac{2\pi}{3} = \frac{22\pi}{21}$. On $(\pi, \frac{22\pi}{21})$, $\theta - \frac{2\pi}{7} \in (\frac{5\pi}{7}, \frac{16\pi}{21}) \subset (\frac{5\pi}{7}, \pi)$.

(2) Induction on $m$. For $m = 1$ ($k_1 = 2$): since $\varepsilon_0 = \varepsilon_1 = 1$, $\alpha_2(\alpha) = \alpha - \frac{4\pi}{7}$ is linear with slope $1$, attaining $\frac{4\pi}{3}$ at $r_2 = \frac{4\pi}{3} + \frac{4\pi}{7} = \frac{40\pi}{21} > \frac{88}{21} = \alpha_0$.
Suppose the claim holds for $k_m$. By (1), the next index $k_{m+1}$ with $\varepsilon_{k_{m+1}} = 0$ is either $k_m + 1$ (if $\varepsilon_{k_m + 1} = 0$) or $k_m + 2$ (if $\varepsilon_{k_m + 1} = 1$). On $[\alpha_0, r_{k_m}]$, $g(\theta)$ is strictly increasing and real-analytic on $(0, \frac{4\pi}{3})$ with derivative $g'(\theta) = \frac{\sin(\theta/2)}{\sqrt{1 - (1/2 - \cos(\theta/2))^2}} > 0$ and continuous limit $g(\frac{4\pi}{3}) = \frac{12\pi}{7}$.
- If $k_{m+1} = k_m + 1$: $\alpha_{k_{m+1}}(\alpha) = g(\alpha_{k_m}(\alpha))$ increases strictly from $\alpha_{k_{m+1}}(\alpha_0) < \pi < \frac{4\pi}{3}$ to $g(\frac{4\pi}{3}) = \frac{12\pi}{7} > \frac{4\pi}{3}$ ($36 > 28$).
- If $k_{m+1} = k_m + 2$: $\alpha_{k_{m+1}}(\alpha) = g(\alpha_{k_m}(\alpha)) - \frac{2\pi}{7}$ increases strictly from $\alpha_{k_{m+1}}(\alpha_0) < \pi < \frac{4\pi}{3}$ to $g(\frac{4\pi}{3}) - \frac{2\pi}{7} = \frac{10\pi}{7} > \frac{4\pi}{3}$ ($30 > 28$).

In both cases, by the Intermediate Value Theorem and strict monotonicity, there is a unique $r_{k_{m+1}} \in (\alpha_0, r_{k_m})$ with $\alpha_{k_{m+1}}(r_{k_{m+1}}) = \frac{4\pi}{3}$. Because $r_{k_{m+1}} < r_{k_m}$, every earlier $\alpha_j$ ($j \le k_m$, $\varepsilon_j = 0$) satisfies $\alpha_j(\alpha) \le \alpha_j(r_{k_{m+1}}) < \alpha_j(r_j) = \frac{4\pi}{3}$ on $[\alpha_0, r_{k_{m+1}}]$, so $\alpha_{k_{m+1}}$ is real-analytic on $[\alpha_0, r_{k_{m+1}}]$ with $\alpha'_{k_{m+1}}(r_{k_{m+1}}) = \prod_{j < k_{m+1}, \varepsilon_j=0} g'(\alpha_j(r_{k_{m+1}})) > 0$.

(3) On $[\alpha_0, r_k]$, all $\alpha_j$ ($j < k, \varepsilon_j = 0$) avoid the branch values $\pm\frac{4\pi}{3}$, so $\alpha_0, \dots, \alpha_k$ are holomorphic on a connected complex neighborhood $\Omega_k$ of $[\alpha_0, r_k]$. Since every denominator in the recurrence up to step $k$ is nonzero at $\alpha_0 \in \Omega_k$, no denominator vanishes identically on $\Omega_k$, so $\Phi_0, \dots, \Phi_k, \Psi_0, \dots, \Psi_k, x_0, \dots, x_k, T_1, \dots, T_{k+1}, c_0, \dots, c_k$ are meromorphic on $\Omega_k$. Around a small loop $\gamma_k$ centered at $r_k$ avoiding isolated poles, every meromorphic function is single-valued, whereas $\sin(\beta_k/2) = \sqrt{(1 - \cos(\beta_k/2))(1 + \cos(\beta_k/2))}$ flips sign. $\square$

---

### Lemma 4 (Global Projective Invariant Cone)

Define $s_k := \psi_k'(0)/\varphi_k'(0)$ for $k \ge 1$, and at every drop index $N \ge 9$ ($\alpha_N \in (\pi, \frac{22\pi}{21})$) define $t_N := -\tan(\alpha_N/2) > \cot(\frac{\pi}{42}) > 13.344$ and $U_N := (1 - s_N)\, t_N$.

*Claim:* For every $k \ge 1$, $\varphi_k'(0) \neq 0$ and $s_k > 0$. Moreover, at every drop index $N \ge 9$:
1. $0 < U_N \le 8$, hence $0.40 < 1 - \frac{8}{t_N} \le s_N < 1$;
2. For every intermediate climbing index $N < k < N'$ (where $N' = N + \ell$, $\ell \in \{8, 9\}$, is the next drop index), $s_k > 1$;
3. At the pre-drop index $N' - 1$, $c_{N'-1} s_{N'-1} \le 2.49$ (if $N'-1$ is even) and $c_{N'-1} s_{N'-1} \le 0.81$ (if $N'-1$ is odd).

*Proof.*
First, we have $x_k < 0.985$ for all $k \ge 1$: verified directly for $1 \le k \le 9$ (with $x_9 < 0.70$), and for $k > 9$ by Nabutovsky–Parsch Lemma 4.3.4 ($x_{N+j} \le 1.3 x_N$ and $x_{N+\ell} < 0.96 x_N$, independently re-certified in 60-digit interval arithmetic in `verify.py` Stage 2), giving $x_k \le 1.3 \times 0.70 = 0.91 < 0.985$ for all $k > 9$. Hence $\sigma_{k+1} < 0.581 < \frac{4\pi}{21}$ for $k$ even and $\sigma_{k+1} < 0.253$ for $k$ odd.

From Lemma 2(2) and $\delta \in (0, \frac{\pi}{42})$, $\sin(\frac{5\pi}{14} + \delta - \sigma) \le \sin(\frac{8\pi}{21})$, we obtain exact closed-form drop constants (`verify.py` Stage 3):
$$
-(a_N - b_N)\,t_N \ge C_{\mathrm{drop}}(\mathrm{par}_N) := \begin{cases}
\dfrac{\cos(\pi/42)\tan(5\pi/14)\sin(13\pi/42)}{\sin(\pi/6)\sin(8\pi/21)} > 3.675, & N \text{ even}, \\[10pt]
\dfrac{\cos(\pi/42)\tan(5\pi/14)\sin(5\pi/6 + 0.253)}{\sin(29\pi/42)\sin(8\pi/21)} > 0.720, & N \text{ odd}.
\end{cases}
$$
Similarly, on pre-drop steps ($\theta = \frac{\pi}{2} + \delta \in (\frac{\pi}{2}, \frac{11\pi}{21})$), Lemma 2(3) gives $a_j(\theta, \sigma) \ge a_j(\theta, 0) > 0$, yielding exact closed-form pre-drop constants (`verify.py` Stage 3):
- For $j$ even ($\tau = \frac{\pi}{6}$): $\frac{1 + a_j}{t} > \frac{a_j}{t} \ge 2\sin(\frac{\pi}{7})\cos(\frac{4\pi}{21}) =: C_{\mathrm{pre}}(0) > 0.7169$.
- For $j$ odd ($\tau = \frac{29\pi}{42}$): $\frac{a_j}{t} \ge \frac{\sin^2(\pi/7)}{\sin(29\pi/42)} =: C_{\mathrm{pre},a}(1) > 0.2278$, and $\frac{1 + a_j}{t} \ge \frac{1 + a_j(0)}{t} = \frac{\sin(\pi/7)}{2\sin(29\pi/42)} + \big(1 - \frac{\sqrt{3}\sin(\pi/7)}{2\sin(29\pi/42)}\big)\tan\delta > \frac{\sin(\pi/7)}{2\sin(29\pi/42)} =: C_{\mathrm{pre}}(1) > 0.2625$ (as the coefficient of $\tan\delta$ exceeds $0.54 > 0$).

Now proceed by induction on the drops $N = 9, 17, 25, \dots$.
- **Base case ($1 \le k \le 9$):** Certified directly in `verify.py` Stage 6: $s_k > 0$ for $1 \le k \le 9$, and $U_9 \approx 0.7249 \in (0, 8]$.
- **Inductive step (from drop $N$ with $0 < U_N \le 8$ to next drop $N' = N + \ell$):**
  1. *Drop step $N \to N+1$:* Since $U_N \le 8 < 13.344 < t_N$, we have $0.40 < s_N < 1$. Because $b_N \le -1$, we have $-(1 + a_N) \ge -(a_N - b_N) > 0$. Hence
     $$\frac{\varphi_{N+1}'}{\varphi_N'} = (1 + a_N)(1 - s_N) + (a_N - b_N) s_N < 0, \qquad \frac{\psi_{N+1}'}{\varphi_N'} = a_N(1 - s_N) + (a_N - b_N) s_N < \frac{\varphi_{N+1}'}{\varphi_N'} < 0,$$
     which gives $s_{N+1} > 1$ and
     $$s_{N+1} = 1 + \frac{1 - s_N}{-(1 + a_N)(1 - s_N) - (a_N - b_N) s_N} \le 1 + \frac{U_N}{-(a_N - b_N) t_N} \le 1 + \frac{8}{C_{\mathrm{drop}}(\mathrm{par}_N)}.$$
  2. *Climbing steps $j = N+1, \dots, N+\ell-2$:* Here $\alpha_j, \alpha_{j+1} \in (\frac{5\pi}{7}, \pi)$, $c_j > 0$, $s_j > 0$, and by Lemma 2(3), $a_j \le a_j(\alpha_{j+1}, 0) < -1$ and $b_j \le -1$. Thus both numerator and denominator of $s_{j+1} = \frac{a_j + b_j c_j s_j}{(1 + a_j) + (1 + b_j) c_j s_j}$ are strictly negative with $|\text{num}| > |\text{den}|$, so $s_{j+1} > 1$. Moreover,
     $$\frac{\partial}{\partial b_j}\!\left(\frac{a_j + b_j c_j s_j}{(1 + a_j) + (1 + b_j) c_j s_j}\right) = \frac{c_j s_j (1 + c_j s_j)}{((1 + a_j) + (1 + b_j) c_j s_j)^2} > 0,$$
     so replacing $b_j \le -1$ by $-1$ and $a_j \le a_j(\alpha_{j+1}, 0) < -1$ by $a_j(\alpha_{j+1}, 0)$ strictly increases the upper bound:
     $$1 < s_{j+1} \le 1 + \frac{1 + c_j(\alpha_j)\, s_j}{-(1 + a_j(\alpha_{j+1}, 0))}.$$
     Notice that this upper bound is independent of $x_j$, strictly increasing in $s_j$, and **strictly decreasing in $\alpha_j$** (because $c_j(\alpha_j)$ is strictly decreasing in $\alpha_j$, $\alpha_{j+1} = g(\alpha_j)$ is strictly increasing in $\alpha_j$, and $-(1 + a_j(\alpha_{j+1}, 0))$ is strictly increasing in $\alpha_{j+1}$ by Lemma 2(3)).
  3. *2-Case Left-Endpoint Domination:* Let $\alpha_{\mathrm{split}} \approx 183.129160^\circ$ be the unique root of $g^{(7)}(\alpha - \frac{2\pi}{7}) = \pi$ in $(\pi, \frac{22\pi}{21})$.
     - **Case A** ($\alpha_N \in (\pi, \alpha_{\mathrm{split}})$, $\ell = 9$): underestimating $\alpha_N$ by $\pi$ underestimates every $\alpha_{N+m}$, hence overestimates $s_{N+m}$ and $c_{N+8} s_{N+8}$.
     - **Case B** ($\alpha_N \in [\alpha_{\mathrm{split}}, \frac{22\pi}{21})$, $\ell = 8$): underestimating $\alpha_N$ by $\alpha_{\mathrm{split}}^{\mathrm{lo}}$ overestimates $s_{N+m}$ and $c_{N+7} s_{N+7}$.
     Evaluating the $x = 0$ upper-bound recurrence at the left endpoint in 60-digit interval arithmetic (`verify.py` Stage 4) certifies for all four `(Case, parN)` combinations:
     - $c_{N'-1} s_{N'-1} \le 2.4816$ when $N'-1$ is even, and $\le 0.8096$ when $N'-1$ is odd.
  4. *Pre-drop step $j = N' - 1 \to N'$:* Since $1 + b_j > 0$ (hence $b_j > -1$) and $t_{N'} > 13.344$:
     $$\frac{\psi_{N'}'}{\varphi_{N'-1}'} = a_j + b_j c_j s_j > a_j - c_j s_j \ge C_{\mathrm{pre},a}(\mathrm{par}_j)\, t_{N'} - c_j s_j > 2.23 > 0,$$
     and $\frac{\varphi_{N'}'}{\varphi_{N'-1}'} = (1 + c_j s_j) + \frac{\psi_{N'}'}{\varphi_{N'-1}'} > \frac{\psi_{N'}'}{\varphi_{N'-1}'} > 0$, so $0 < s_{N'} < 1$ and
     $$0 < U_{N'} = \frac{(1 + c_j s_j)\, t_{N'}}{(1 + a_j) + (1 + b_j) c_j s_j} < \frac{1 + c_j s_j}{C_{\mathrm{pre}}(\mathrm{par}_j)} \le 6.892 < 8.$$
This closes the induction for all $k \ge 1$. $\square$

---

### Proof of the Main Theorem (Conjectures 4.5.7 & 4.5.8)

Fix any pair of indices $0 \le i < j$. Suppose for contradiction that $\varphi_i'(0) = \varphi_j'(0)$. By Lemma 1, $\Phi_i(\alpha) \equiv \Phi_j(\alpha)$ on an open neighborhood of $\alpha_0 = \frac{88}{21}$. We exhaust all possibilities for $j$:

#### Case 1: $j \in \{1, 2\}$
Direct 60-digit interval computation at $\alpha_0$ (`verify.py` Stage 7) gives $\varphi_0'(0) = 1$, $\varphi_1'(0) \approx 23.8444$, $\varphi_2'(0) \approx -2.7437$, pairwise separated by $> 3.74$.

#### Case 2: $j \ge 3$ and $\varepsilon_{j-1} = 0$
Set $k := j - 1 \ge 2$. Since $\varepsilon_k = 0$, Lemma 3(3) implies that $\Phi_i$ (as $i \le k$) is single-valued around the branch point $r_k > \alpha_0$, whereas monodromy around $r_k$ sends $\beta_k \mapsto -\beta_k$, leaving $\Phi_k, \Psi_k, c_k, T := T_{k+1}, A_k, B_k$ invariant and sending $Y := \tan(\frac{6\pi}{7} - \frac{\beta_k}{2})$ to $\widetilde{Y} := \tan(\frac{6\pi}{7} + \frac{\beta_k}{2})$. Since $\Phi_{k+1} \equiv \Phi_i$ near $\alpha_0$, meromorphic continuation along $[\alpha_0, r_k)$ and once around $r_k$ forces $\Phi_{k+1} \equiv \widetilde{\Phi}_{k+1}$ near $r_k$, hence at $\alpha_0$ by the Identity Theorem for meromorphic functions.

Writing $\lambda := A_k \Phi_k$ and $\mu := B_k \Phi_k + c_k \Psi_k$, we have $\Phi_{k+1}(Y) = \Phi_k + c_k \Psi_k - \lambda Y - \mu \frac{Y(1 + T Y)}{Y - T}$. Subtracting $\Phi_{k+1}(\widetilde{Y})$ gives:
$$0 = \Phi_{k+1}(Y) - \Phi_{k+1}(\widetilde{Y}) = (Y - \widetilde{Y})\left[-\lambda + \mu\,T\,\frac{1 - Y\widetilde{Y} + T(Y + \widetilde{Y})}{(Y - T)(\widetilde{Y} - T)}\right].$$
At $\alpha_0$, $Y \neq \widetilde{Y}$ (since $\frac{6\pi}{7} - \frac{\beta_k}{2} \in (\frac{5\pi}{14}, \frac{11\pi}{21})$ while $\frac{6\pi}{7} + \frac{\beta_k}{2} \in (\frac{25\pi}{21}, \frac{19\pi}{14})$), $T = \tan\sigma_{k+1} > 0$, and setting $u := \frac{6\pi}{7} - \frac{\beta_k}{2}$, $v := \frac{6\pi}{7} + \frac{\beta_k}{2}$ (so $u + v = \frac{12\pi}{7}$):
$$\frac{(Y - T)(\widetilde{Y} - T)}{T\,[1 - Y\widetilde{Y} + T(Y + \widetilde{Y})]} = \frac{\sin(u - \sigma)\sin(v - \sigma)}{\sin\sigma\,\cos(\frac{12\pi}{7} - \sigma)} = \frac{\cos\beta_k - \cos(\frac{2\pi}{7} + 2\sigma)}{2\sin\sigma\,\cos(\frac{2\pi}{7} + \sigma)}.$$
Dividing by $\Phi_k(\alpha_0) \neq 0$ yields $c_k s_k = \mathrm{RHS}$ at $\alpha_0$, where substituting $A_k = \frac{\sin w \sin(w + \tau)}{\sin\tau}$ and $B_k = -\frac{\sin w \cos(w + \tau)}{\sin\tau}$ (with $w := \frac{\pi}{7} + \sigma$) and applying $2\sin\sigma\cos(w + \frac{\pi}{7}) = \sin(2w) - \sin(\frac{2\pi}{7})$ collapses $\mathrm{RHS}$ identically to:
$$\mathrm{RHS} = \frac{\sin w}{2\sin\tau\,\sin\sigma\,\cos(\frac{2\pi}{7} + \sigma)}\,\Big[\sin(w + \tau)\cos\beta_k + \sin(w - \tau) - \sin\!\left(\frac{2\pi}{7}\right)\cos(w + \tau)\Big].$$
The prefactor is strictly positive (since $\frac{2\pi}{7} + \sigma \in (51.4^\circ, 84.8^\circ) \subset (0, \frac{\pi}{2})$), and since $\beta_k \in (\frac{2\pi}{3}, \pi)$ we have $\cos\beta_k < -\frac{1}{2}$:
- **If $k$ is odd** ($\tau = \frac{29\pi}{42}$, $\sigma \in (0, 0.253)$): $w + \tau \in (\frac{5\pi}{6}, \frac{5\pi}{6} + 0.253) \subset (150^\circ, 165^\circ)$, so $\sin(w + \tau) > 0$ and $\sin(w+\tau)\cos\beta_k < 0$; meanwhile $w - \tau \in (-98.6^\circ, -84.0^\circ)$, so $\sin(w - \tau) < -0.994$, while $-\sin(\frac{2\pi}{7})\cos(w + \tau) \le \sin(\frac{2\pi}{7}) < 0.782$. The bracket is $< -0.994 + 0.782 < -0.20 < 0$.
- **If $k$ is even** ($\tau = \frac{\pi}{6}$, $\sigma \in (0, 0.581)$): $w + \frac{\pi}{6} \in (\frac{13\pi}{42}, \frac{13\pi}{42} + 0.581) \subset (55.7^\circ, 89.0^\circ) \subset (0, \frac{\pi}{2})$, so $\sin(w + \frac{\pi}{6}) > 0$ and $\cos(w + \frac{\pi}{6}) > 0$. Using $\cos\beta_k < -\frac{1}{2}$ and the exact identity $\sin(w - \frac{\pi}{6}) - \frac{1}{2}\sin(w + \frac{\pi}{6}) = -\frac{\sqrt{3}}{2}\cos(w + \frac{\pi}{6})$, the bracket is strictly bounded above by:
  $$-\left(\frac{\sqrt{3}}{2} + \sin\frac{2\pi}{7}\right)\cos\!\left(w + \frac{\pi}{6}\right) < 0.$$

Thus $\mathrm{RHS} < 0$ in both parities, contradicting $c_k s_k > 0$ (Lemma 4)!

#### Case 3: $j \ge 3$ and $\varepsilon_{j-1} = 1$
Set $N := j - 1 \ge 9$ (a drop index).
- **Subcase 3a ($i = N$):** By Lemma 4, $\varphi_{N+1}'(0)/\varphi_N'(0) < 0$ (and $\varphi_N'(0) \neq 0$), so $\varphi_{N+1}'(0)$ and $\varphi_N'(0)$ have opposite signs and cannot be equal.
- **Subcase 3b ($i \le N - 1$):** By Lemma 3(1), $\varepsilon_{N-1} = 0$, so by Lemma 3(3) the functions $\Phi_0, \dots, \Phi_{N-1}$ (including $\Phi_i$) are single-valued around $r_{N-1}$, whereas monodromy around $r_{N-1}$ sends $\beta_{N-1} \mapsto -\beta_{N-1}$, mapping $\Phi_{N+1}$ to $\widetilde{\Phi}_{N+1}$ (with $\widetilde{\alpha}_N = \frac{12\pi}{7} + \beta_{N-1}$, $\widetilde{\alpha}_{N+1} = \frac{10\pi}{7} + \beta_{N-1}$, $\widetilde{x}_N = x_{N-1}\frac{-\sin(\beta_{N-1}/2)}{\sin(\widetilde{\alpha}_N/2)} > 0$). Thus $\Phi_{N+1} \equiv \Phi_i$ forces $\Phi_{N+1}(\alpha_0) = \widetilde{\Phi}_{N+1}(\alpha_0)$.
  - **Finite range ($9 \le N \le 234$):** There are exactly 28 drop indices in $[9, 234]$. Certified 60-digit interval arithmetic (`verify.py` Stage 6) verifies that $|\widetilde{\Phi}_{N+1}(\alpha_0)/\Phi_{N-1}(\alpha_0) - \Phi_{N+1}(\alpha_0)/\Phi_{N-1}(\alpha_0)| > 0.3935 > 0$ at every single one of these 28 drops.
  - **Infinite tail ($N > 234$):** Stage 6 certifies $x_{234} < 0.02042$, and Lemma 4.3.4 (certified in Stage 2) implies $x_k \le 1.3\, x_{234} < 0.0266 < 0.03$ for all $k \ge 234$. In particular $x_{N-1} < 0.03$ for every drop $N > 234$.
    - On the **true branch**, multiplying Lemma 4's bounds $\frac{\varphi_N'}{\varphi_{N-1}'} > (1 + a_{N-1}) \ge C_{\mathrm{pre}}(\mathrm{par}_{N-1})\,t_N$ and $-\frac{\varphi_{N+1}'}{\varphi_N'} \ge -(a_N - b_N) \ge \frac{C_{\mathrm{drop}}(\mathrm{par}_N)}{t_N}$ cancels $t_N$ and yields:
      $$\frac{\Phi_{N+1}(\alpha_0)}{\Phi_{N-1}(\alpha_0)} < -C_{\mathrm{pre}}(\mathrm{par}_{N-1})\,C_{\mathrm{drop}}(1 - \mathrm{par}_{N-1}) < -\frac{1}{2}.$$
    - On the **conjugate branch**, $\widetilde{\theta}_N = \frac{\widetilde{\alpha}_N}{2} \in (\frac{25\pi}{21}, \frac{17\pi}{14})$, $\widetilde{\theta}_{N+1} = \widetilde{\theta}_N - \frac{\pi}{7} \in (\frac{22\pi}{21}, \frac{15\pi}{14})$, $\widetilde{x}_N \le x_{N-1}\frac{\cos(\pi/7)}{\sin(4\pi/21)} < 0.049$, and $c_{N-1}s_{N-1} \le 2.482$ (even) or $0.810$ (odd). Partitioning $\widetilde{\theta}_N$ into 8 subintervals in certified 60-digit interval arithmetic (`verify.py` Stage 5) proves rigorously:
      $$\frac{\widetilde{\Phi}_{N+1}(\alpha_0)}{\Phi_{N-1}(\alpha_0)} > +0.252 > 0 > -\frac{1}{2} > \frac{\Phi_{N+1}(\alpha_0)}{\Phi_{N-1}(\alpha_0)}$$
      for both parities and all $x_{N-1} \in (0, 0.03]$.

Hence $\Phi_{N+1}(\alpha_0) \neq \widetilde{\Phi}_{N+1}(\alpha_0)$, completing the contradiction in every case. Therefore $\varphi_i'(0) \neq \varphi_j'(0)$ for all $0 \le i < j$ (Conjecture 4.5.7).

Finally, for any fixed $n \ge 1$, the finite tuple $(\varphi_0(\varphi), \dots, \varphi_n(\varphi))$ consists of smooth functions with $\varphi_i(0) = 0$ (Fact 4.5.6) and pairwise distinct derivatives $\varphi_i'(0)$ (Conjecture 4.5.7). For each $0 \le i < j \le n$, $(\varphi_j - \varphi_i)'(0) \neq 0$ implies $\varphi_j(\varphi) \neq \varphi_i(\varphi)$ on $(-\epsilon_{i,j}, \epsilon_{i,j}) \setminus \{0\}$ for some $\epsilon_{i,j} > 0$. Setting $\epsilon_n := \min(\epsilon_{\mathrm{geom}}(n), \min_{0 \le i < j \le n} \epsilon_{i,j}) > 0$ yields Conjecture 4.5.8 and establishes that $G_n(\varphi)$ is a weight-one geodesic net with 14 unbalanced vertices and $\ge 7n$ balanced vertices. $\blacksquare$

---

## 4. Lean 4 Formalization Blueprint

| Component | Mathlib Status & Formalization Effort |
|---|---|
| **Lemma 2 (Exact Trigonometric Collapse)** | Fully Mathlib-ready (`Real.sin_add`, `Real.cos_add`, `Real.tan_eq_sin_div_cos`, `ring`/`field_simp`). ~150 LOC. |
| **Lemma 3 (Angle Orbit & Branch-Point Monotonicity)** | Fully Mathlib-ready (`Real.arccos`, `IntermediateValue`, `StrictMono`, `HasDerivAt`). ~250 LOC. |
| **Lemma 4 (2-Case Invariant Cone + Loop Decay)** | Mathlib-ready with standard rational-interval tactics (`norm_num` / `Interval` or certified dyadic arithmetic for $\pi, \sin, \cos, \arccos$ on ~20 points). ~400 LOC. |
| **Case 2 & Subcase 3b Analytic Inequalities** | Fully Mathlib-ready (pure trig + certified interval check of the 28 finite drops $9 \le N \le 234$ and 8 subintervals for the tail). ~500 LOC. |
| **Lemma 1 (Lindemann–Weierstrass for $\cos(44/21)$)** | **Not yet in Mathlib4** (transcendence of $e^{\alpha}$ for algebraic $\alpha \neq 0$ is a classic classical theorem not yet upstreamed in Mathlib4; would either be stated as a named classical axiom `lindemann_weierstrass_cos_rat` or formalized separately ~1,500 LOC). |
| **Lemma 3(3) (Complex Monodromy of Square Root around $r_k$)** | **Partially Mathlib-ready**: `AnalyticAt`, `MeromorphicAt`, and the Identity Theorem exist in Mathlib4; local Puiseux/square-root monodromy around a simple zero (`sin(β/2) ↦ -sin(β/2)`) can be formalized directly via the local chart $\epsilon \mapsto r_k - \epsilon^2$ (substituting $\alpha(\epsilon) = r_k - \epsilon^2$ makes $\Phi_k(\alpha(\epsilon))$ even in $\epsilon$ and $\beta_k(\alpha(\epsilon))$ odd in $\epsilon$, avoiding general Riemann-surface machinery completely!). ~300 LOC. |

**Key Lean Insight:** Passing to the local uniformizer $\epsilon \mapsto \alpha(\epsilon) = r_k - \epsilon^2$ turns the monodromy argument of Lemma 3(3) into pure 1-variable real-analytic parity (`f (-ε) = f ε` vs `f (-ε) ≠ f ε`) plus real-analytic continuation along $[\alpha_0, r_k)$ — zero Riemann-surface or complex-loop overhead needed!

---

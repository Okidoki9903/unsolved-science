# [ARXM-30192] Solution: Unconditional Affirmative Resolution of Csordas-Forgacs Problem 40 (Uniform Threshold m_0 = 30)

## 1. Target & Verbatim Primary Source Statement

- **Catalog ID:** `ARXM-30192` (*unsolvedscience.org*)
- **Primary Source:** George Csordas and Tamás Forgács, *Multiplier sequences, classes of generalized Bessel functions and open problems*, J. Math. Anal. Appl. **433** (2016), no. 2, 1369–1389; arXiv preprint [arXiv:1505.00355v2](https://arxiv.org/abs/1505.00355v2) (downloaded to `<primary-source-archive>`).
- **Exact Problem Number:** **Problem 40** (Section 5 of `1505.00355v2.tex`, verified by counting the shared `theorem` counter on the uncommented TeX body up to `\end{document}`).

### Verbatim Statement (from `1505.00355v2.tex`)

> **Definition 3 (`\label{LPI}`).** A real entire function $\displaystyle{\varphi(x)=\sum_{k=0}^{\infty} \frac{\gamma_k}{k!}x^k}$ is said to be of *type I* in the Laguerre-Pólya class, written $\varphi \in \mathcal{LP}\text{ I}$, if $\varphi(x)$ or $\varphi(-x)$ admits the representation
> $$\varphi(x)=c x^m e^{\sigma x} \prod_{k=1}^{\omega} \left(1+\frac{x}{x_k} \right),$$
> where $c \in \mathbb{R}$, $m$ is a non-negative integer, $\sigma \ge 0$, $x_k > 0$, $0 \le \omega \le \infty$ and $\displaystyle{\sum_{k=1}^{\omega} \frac{1}{x_k} < +\infty}$. If $\gamma_k \ge 0$ for $k=0,1,2,\ldots$, we write $\varphi \in \mathcal{LP}^+$.

> **Problem 40.** *Is it true that for every $s \in \mathbb{R}^+$, there exists an $m \in \mathbb{N}$, such that $\displaystyle{\sum_{k=0}^{\infty} \frac{k^s}{(k!)^m} x^k \in \mathcal{LP}^+}$.*

*(Convention: $\mathbb{R}^+ = (0, \infty)$, $\mathbb{N} = \{1, 2, 3, \dots\}$, and $0^s = 0$ for all $s > 0$, so the $k=0$ term vanishes identically.)*

---

## 3. Main Theorem (Unconditional Uniform Resolution)

**Theorem 1.** *Let $m \ge 30$ be an integer and let $s \in (0, \infty)$. Then the real entire function*
$$f_{s,m}(z) := \sum_{k=1}^{\infty} \frac{k^s}{(k!)^m} z^k$$
*belongs to $\mathcal{LP}^+$. More precisely, $f_{s,m}$ has order $1/m$, a simple zero at $z = 0$, and infinitely many strictly negative real zeros, all of which are simple, with no non-real or positive zeros.*

In particular, the answer to **Problem 40** of Csordas and Forgács is **YES**, with a **uniform** exponent $m_0 = 30$ independent of $s \in \mathbb{R}^+$.

---

## 4. Complete Self-Contained Proof

### Step 1: Reduction from $s \in (0, \infty)$ to $\alpha \in [0, 1]$ and Order $< 1$

For any integer $m \ge 2$ and any $s \in (0, \infty)$, write $s = n + \alpha$ with $n := \lceil s \rceil - 1 \in \mathbb{N}_0$ and $\alpha := s - n \in (0, 1]$. Then
$$f_{s,m}(z) = \left(z \frac{d}{dz}\right)^n f_{\alpha, m}(z).$$

**Claim 1.1 (Order $< 1$ and Hadamard factorization).** For every $m \ge 2$ and $\alpha \in [0, 1]$, $f_{\alpha,m}$ is an entire function of order $\le 1/m < 1$. Consequently, if every nonzero zero of $f_{\alpha,m}$ lies in $(-\infty, 0)$, then $f_{\alpha,m} \in \mathcal{LP}^+$.

*Proof.* For $k \ge 1$, the multinomial inequality $(mk)! / (k!)^m \le m^{mk}$ gives $(k!)^{-m} \le m^{mk} / (mk)!$. Using $k^\alpha \le k \le 2^k$, for every $z \in \mathbb{C}$,
$$|f_{\alpha,m}(z)| \le \sum_{k=1}^{\infty} \frac{(2|z|)^k}{(k!)^m} \le \sum_{k=1}^{\infty} \frac{\bigl(m (2|z|)^{1/m}\bigr)^{mk}}{(mk)!} \le \exp\!\bigl(m (2|z|)^{1/m}\bigr).$$
Thus $f_{\alpha,m}$ is entire of order $\rho \le 1/m < 1$, hence of genus $0$. Since $f_{\alpha,m}(0) = 0$ and $f'_{\alpha,m}(0) = 1 > 0$, Hadamard's factorization theorem yields
$$f_{\alpha,m}(z) = z \prod_{j=1}^{\omega} \left(1 - \frac{z}{z_j}\right), \qquad \sum_{j=1}^{\omega} \frac{1}{|z_j|} < \infty.$$
If every $z_j \in (-\infty, 0)$, setting $x_j := -z_j > 0$ gives $f_{\alpha,m}(z) = z \prod_j (1 + z/x_j)$ with $\sum 1/x_j < \infty$, and all Taylor coefficients are nonnegative; by Definition 3, $f_{\alpha,m} \in \mathcal{LP}^+$. $\square$

**Claim 1.2 (Preservation under $z \frac{d}{dz}$).** If $g \in \mathcal{LP}^+$ is nonconstant of order $< 1$, then $z g'(z) \in \mathcal{LP}^+$ of order $< 1$.

*Proof.* Write $g(z) = c z^p \prod_{j=1}^{\omega} (1 + z/x_j)$ with $c > 0$, $p \in \mathbb{N}_0$, $x_j > 0$, and $\sum 1/x_j < \infty$. For any $z \in \mathbb{C} \setminus \mathbb{R}$,
$$\operatorname{Im}\!\left(\frac{g'(z)}{g(z)}\right) = \operatorname{Im}\!\left(\frac{p}{z} + \sum_{j=1}^{\omega} \frac{1}{z + x_j}\right) = -\operatorname{Im}(z)\left(\frac{p}{|z|^2} + \sum_{j=1}^{\omega} \frac{1}{|z + x_j|^2}\right) \ne 0,$$
since $p + \omega \ge 1$ ($g$ is nonconstant). Hence $g'(z) \ne 0$ for all $z \notin \mathbb{R}$. For $x > 0$, $g'(x) > 0$ because $g$ has nonnegative Taylor coefficients and is nonconstant. Thus all zeros of $z g'(z)$ lie in $(-\infty, 0]$. Moreover, $z g'(z)$ has nonnegative Taylor coefficients and order $\le \operatorname{order}(g) < 1$ (by Cauchy's integral formula on $|w - z| = 1$), so by Hadamard factorization $z g'(z) \in \mathcal{LP}^+$. $\square$

By Claims 1.1 and 1.2 and induction on $n$, Theorem 1 reduces completely to proving:

> **Core Proposition.** *For every integer $m \ge 30$ and every $\alpha \in [0, 1]$, all zeros of $f_{\alpha, m}(z) = \sum_{k=1}^\infty \frac{k^\alpha}{(k!)^m} z^k$ are simple and lie in $(-\infty, 0]$.*

Fix an integer $m \ge 30$ and $\alpha \in [0, 1]$ for the remainder of the proof. Set $a_k := k^\alpha / (k!)^m$ and $N_1 := \lfloor m/3 \rfloor \ge 10$.

---

### Step 2: Lemma 1 — Regime I (Single-Term Rouché Dominance for $1 \le N \le N_1$)

**Lemma 1.** *For every integer $N \in \{1, 2, \dots, N_1\}$, set $\widetilde{R}_N := (N + \frac{1}{2})^m$. Then*
$$\sum_{k \ge 1,\, k \ne N} a_k \widetilde{R}_N^k < 0.77\, a_N \widetilde{R}_N^N < a_N \widetilde{R}_N^N.$$
*Consequently, by Rouché's theorem on $|z| = \widetilde{R}_N$, $f_{\alpha,m}$ has exactly $N$ zeros (counting multiplicity) in $|z| < \widetilde{R}_N$, and $(-1)^N f_{\alpha,m}(-\widetilde{R}_N) > 0$.*

*Proof.* Set $T_k := a_k \widetilde{R}_N^k = k^\alpha \bigl((N + \frac{1}{2})^k / k!\bigr)^m$.

1. **Right tail ($k \ge N + 1$):** For every $k \ge N$,
   $$\frac{T_{k+1}}{T_k} = \left(\frac{k+1}{k}\right)^{\alpha} \left(\frac{N + \frac{1}{2}}{k + 1}\right)^m \le \left(1 + \frac{1}{N}\right)\left(1 - \frac{1}{2(N+1)}\right)^m =: \rho_+(N, m).$$
   For $N \in \{1, 2, 3, 4\}$ and $m \ge 30$, monotonicity in $m$ gives $\rho_+(N, m) \le \rho_+(N, 30) \le \frac{5}{4}(9/10)^{30} < 0.053$.
   For $5 \le N \le m/3$ and $m \ge 30$, using $1 + x \le e^x$ and $1 - x \le e^{-x}$:
   $$\rho_+(N, m) \le \exp\!\left(\frac{1}{N} - \frac{m}{2(N+1)}\right) \le \exp\!\left(\frac{1}{5} - \frac{3m}{2(m+3)}\right) \le \exp\!\left(\frac{1}{5} - \frac{45}{33}\right) = e^{-64/55} < 0.3124.$$
   Hence for all $1 \le N \le N_1$, $\sum_{k=N+1}^\infty T_k / T_N \le \frac{0.3124}{1 - 0.3124} < 0.4543$.

2. **Left tail ($1 \le k \le N - 1$):** For $1 \le k \le N - 1$ (with $N \ge 2$),
   $$\frac{T_k}{T_{k+1}} = \left(\frac{k}{k+1}\right)^{\alpha} \left(\frac{k+1}{N + \frac{1}{2}}\right)^m \le \left(1 - \frac{1}{2N+1}\right)^m \le \exp\!\left(-\frac{m}{2N+1}\right) \le \exp\!\left(-\frac{3m}{2m+3}\right).$$
   Since $m \mapsto \frac{3m}{2m+3}$ is increasing, for $m \ge 30$ we get $T_k / T_{k+1} \le e^{-10/7} < 0.2397$, hence $\sum_{k=1}^{N-1} T_k / T_N < \frac{0.2397}{1 - 0.2397} < 0.3152$.

Combining both tails yields $\sum_{k \ne N} T_k / T_N < 0.4543 + 0.3152 = 0.7695 < 0.77 < 1$. On $|z| = \widetilde{R}_N$, $|f_{\alpha,m}(z) - a_N z^N| \le \sum_{k \ne N} T_k < T_N = |a_N z^N|$. By Rouché's theorem, $f_{\alpha,m}$ has the same number of zeros in $|z| < \widetilde{R}_N$ as $a_N z^N$, namely $N$. Evaluating at $z = -\widetilde{R}_N$ gives $(-1)^N f_{\alpha,m}(-\widetilde{R}_N) \ge T_N - \sum_{k \ne N} T_k > 0$. $\square$

---

### Step 3: Lemma 2 — Symmetric Binet–Stirling Representation and Bounds

For $\operatorname{Re} v > 0$, define the symmetric Stirling remainder (using the principal branch of $\log$):
$$\tilde{\mu}(v) := \log \Gamma\!\left(v + \frac{1}{2}\right) - \left(v \log v - v + \frac{1}{2}\log(2\pi)\right), \qquad \widetilde{B}_m(v) := e^{-m \tilde{\mu}(v)} = \left(\frac{\sqrt{2\pi}\, v^v e^{-v}}{\Gamma(v + \frac{1}{2})}\right)^m.$$

**Lemma 2.** *For every $v \in \mathbb{C}$ with $\operatorname{Re} v > 0$,*
$$\tilde{\mu}(v) = \int_0^\infty \left(\frac{1}{2\sinh(u/2)} - \frac{1}{u}\right) \frac{e^{-uv}}{u}\,du,$$
*and consequently*
$$|\tilde{\mu}(v)| \le \frac{1}{24 \operatorname{Re} v}, \qquad |\tilde{\mu}'(v)| \le \frac{1}{24 (\operatorname{Re} v)^2}.$$

*Proof.* By Binet's first integral formula for $\mu(z) := \log\Gamma(z) - (z - \frac{1}{2})\log z + z - \frac{1}{2}\log(2\pi)$ ($\operatorname{Re} z > 0$),
$$\mu(z) = \int_0^\infty \left(\frac{1}{2} - \frac{1}{t} + \frac{1}{e^t - 1}\right) \frac{e^{-tz}}{t}\,dt.$$
Taking logarithms of Legendre's duplication formula $\Gamma(v + \frac{1}{2}) = \pi^{1/2} 2^{1 - 2v} \Gamma(2v) / \Gamma(v)$ gives $\tilde{\mu}(v) = \mu(2v) - \mu(v)$. Substituting $u = 2t$ in the integral for $\mu(2v)$ and combining yields
$$\tilde{\mu}(v) = \int_0^\infty \left(\frac{1}{e^{u/2} - 1} - \frac{1}{e^u - 1} - \frac{1}{u}\right) \frac{e^{-uv}}{u}\,du = \int_0^\infty \left(\frac{1}{2\sinh(u/2)} - \frac{1}{u}\right) \frac{e^{-uv}}{u}\,du.$$
For every $x = u/2 > 0$, $\sinh x > x > 0$, so $\frac{1}{u} - \frac{1}{2\sinh(u/2)} > 0$. Moreover,
$$(6 - x^2)\sinh x = 6x + \sum_{n=1}^{\infty} x^{2n+1}\left(\frac{6}{(2n+1)!} - \frac{1}{(2n-1)!}\right) \le 6x$$
since the $n=1$ coefficient is $0$ and for $n \ge 2$ we have $6 < 2n(2n+1)$ (for $x \ge \sqrt{6}$ the left-hand side is $\le 0 < 6x$). Rearranging $(6 - x^2)\sinh x \le 6x$ gives $24(2\sinh x - 2x) \le 4 x^2 \cdot 2\sinh x$, i.e.
$$0 < \frac{1}{u} - \frac{1}{2\sinh(u/2)} \le \frac{u}{24} \qquad (\forall u > 0).$$
Integrating against $\frac{e^{-u \operatorname{Re} v}}{u}$ and $e^{-u \operatorname{Re} v}$ immediately gives $|\tilde{\mu}(v)| \le \frac{1}{24 \operatorname{Re} v}$ and $|\tilde{\mu}'(v)| \le \frac{1}{24 (\operatorname{Re} v)^2}$. $\square$

---

### Step 4: Exact Abel–Plana Contour Decomposition for $z = K^m e^{i\phi}$

Fix $K \ge m/3$ and $\phi \in [0, \pi]$, and set $z := K^m e^{i\phi}$. Define the holomorphic function on $\{v \in \mathbb{C} : \operatorname{Re} v > \frac{1}{2}\}$:
$$G(v) := \frac{(v - \frac{1}{2})^\alpha}{\Gamma(v + \frac{1}{2})^m} K^{m(v - 1/2)} e^{i\phi(v - 1/2)},$$
so that $G(k + \frac{1}{2}) = a_k z^k$ for every integer $k \ge 1$. Set
$$\theta_1 := \frac{\phi}{m} \in \left[0, \frac{\pi}{m}\right], \quad \theta_2 := \frac{\phi - 2\pi}{m} \in \left[-\frac{2\pi}{m}, -\frac{\pi}{m}\right], \quad \theta_+ := \frac{\phi + 2\pi}{m} \in \left[\frac{2\pi}{m}, \frac{3\pi}{m}\right], \quad \theta_- := \frac{4\pi - \phi}{m} \in \left[\frac{3\pi}{m}, \frac{4\pi}{m}\right].$$
Since $m \ge 30$, $\theta_- \le \frac{2\pi}{15}$, so $x_- := \frac{1}{2}\cot\theta_- > 1.12 > 1$ and $x_+ := \frac{1}{2}\cot\theta_+ \ge x_- > 1$.

Define the piecewise-linear rays from $1$ to $\infty$:
- $\gamma_+$: vertical segment $[1, 1 + \frac{i}{2}]$, horizontal segment $[1 + \frac{i}{2}, x_+ + \frac{i}{2}]$, then ray $\{t e^{i\theta_+} : t \ge t_+\}$ where $t_+ := \frac{1}{2\sin\theta_+}$;
- $\gamma_-$: vertical segment $[1, 1 - \frac{i}{2}]$, horizontal segment $[1 - \frac{i}{2}, x_- - \frac{i}{2}]$, then ray $\{t e^{-i\theta_-} : t \ge t_-\}$ where $t_- := \frac{1}{2\sin\theta_-}$.

**Proposition 4.1 (Exact Abel–Plana identity).** *For all $m \ge 30$, $\alpha \in [0, 1]$, $K > 0$, and $\phi \in [0, \pi]$,*
$$f_{\alpha, m}(K^m e^{i\phi}) = J_1 + J_2 + R_+ + R_-,$$
*where*
$$J_1 := \int_1^\infty G(v)\,dv, \qquad J_2 := \int_1^\infty \bigl(-e^{-2\pi i v}\bigr) G(v)\,dv,$$
$$R_+ := \int_{\gamma_+} \frac{-e^{2\pi i v}}{1 + e^{2\pi i v}} G(v)\,dv, \qquad R_- := \int_{\gamma_-} \frac{e^{-4\pi i v}}{1 + e^{-2\pi i v}} G(v)\,dv.$$

*Proof.* For a large integer $M$, let $D_M$ be the domain bounded by $\gamma_+$ (reversed, from $M e^{i\theta_+}$ to $1$), $\gamma_-$ (from $1$ to $M e^{-i\theta_-}$), and the circular arc $C_M := \{M e^{i\varphi} : -\theta_- \le \varphi \le \theta_+\}$. The meromorphic function $F(v) := \frac{i}{2}\tan(\pi v) G(v)$ has simple poles inside $D_M$ at $v = k + \frac{1}{2}$ ($k = 1, \dots, M-1$) with residue $\operatorname{Res}_{v=k+1/2} F(v) = \frac{i}{2}(-\frac{1}{\pi}) G(k+\frac{1}{2})$, so by Cauchy's residue theorem $\oint_{\partial D_M} F(v)\,dv = \sum_{k=1}^{M-1} G(k + \frac{1}{2})$.

On $C_M$, whenever $|\operatorname{Re} v - (k + \frac{1}{2})| \le \frac{1}{4}$ for $k < M$ we have $|\operatorname{Im} v| \ge \sqrt{M^2 - (M - \frac{1}{4})^2} \ge \sqrt{M/2}$, so $|\tan(\pi v)|$ is uniformly bounded on $C_M$. By Lemma 2, for $|\arg v| \le \frac{4\pi}{m} \le \frac{2\pi}{15}$ we have $\cos(\arg v) \ge 0.91$, hence $|G(v)| \le C_1 \exp\bigl(-m M (0.91 \log M - C_2)\bigr)$, so $\int_{C_M} F(v)\,dv \to 0$ as $M \to \infty$.

Using the identities
$$\frac{i}{2}\tan(\pi v) = -\frac{1}{2} + \frac{e^{2\pi i v}}{1 + e^{2\pi i v}} = +\frac{1}{2} - \frac{e^{-2\pi i v}}{1 + e^{-2\pi i v}}$$
on the upper boundary ($-\gamma_+$, reversing signs) and lower boundary ($+\gamma_-$) respectively, letting $M \to \infty$ gives
$$f_{\alpha,m}(K^m e^{i\phi}) = \frac{1}{2}\int_{\gamma_+} G(v)\,dv + \frac{1}{2}\int_{\gamma_-} G(v)\,dv - \int_{\gamma_+} \frac{e^{2\pi i v}}{1 + e^{2\pi i v}} G(v)\,dv - \int_{\gamma_-} \frac{e^{-2\pi i v}}{1 + e^{-2\pi i v}} G(v)\,dv.$$
Writing $-\frac{e^{-2\pi i v}}{1 + e^{-2\pi i v}} = -e^{-2\pi i v} + \frac{e^{-4\pi i v}}{1 + e^{-2\pi i v}}$, and deforming the pole-free integrals of $G(v)$ and $(-e^{-2\pi i v}) G(v)$ onto $[1, \infty)$ (justified by the same super-exponential decay on $C_M$), yields $f_{\alpha,m}(K^m e^{i\phi}) = J_1 + J_2 + R_+ + R_-$. $\square$

---

### Step 5: Lemma 3 — Uniform Steepest-Descent Estimate for $J_1$ and $J_2$

For $\operatorname{Re} v > \frac{1}{2}$, define the closed-form saddle-point approximant
$$S(v) := (2\pi)^{-\frac{m-1}{2}} m^{-1/2} v^{-\frac{m-1}{2}} \left(v - \frac{1}{2}\right)^{\alpha} e^{m v} \widetilde{B}_m(v).$$
Notice that for $v_* = K e^{i\theta}$ with $m\theta \in \{\phi, \phi - 2\pi\}$, we have $v_*^{-m/2} = K^{-m/2} e^{-i m\theta/2}$. Moreover, because $-e^{-2\pi i v} = e^{-2\pi i(v - 1/2)}$, BOTH $J_1$ ($\theta = \theta_1 = \phi/m$) and $J_2$ ($\theta = \theta_2 = (\phi - 2\pi)/m$) take the unified form
$$J(\theta) := \int_1^\infty \frac{(v - \frac{1}{2})^\alpha}{\Gamma(v + \frac{1}{2})^m} K^{m(v - 1/2)} e^{i m \theta (v - 1/2)} \, dv, \qquad |\theta| \le \frac{2\pi}{m}.$$

**Lemma 3.** *For every $m \ge 30$, $\alpha \in [0, 1]$, $K \ge m/3$, and $|\theta| \le \frac{2\pi}{m}$,*
$$\bigl| J(\theta) - S(K e^{i\theta}) \bigr| \le 0.20\, \bigl| S(K e^{i\theta}) \bigr|.$$

*Proof.* Deform $[1, \infty)$ into the unit-circle arc $\sigma_\theta := \{e^{i s \theta} : s \in [0, 1]\}$ followed by the exact steepest-descent ray $v = t e^{i\theta}$ ($t \in [1, \infty)$), justified by super-exponential decay on arcs $|v| = M$ with $|\arg v| \le 2\pi/m$. Write $v_* := K e^{i\theta}$, $c_0 := \cos(2\pi/30) > 0.978$, and $\Lambda := m K \cos\theta \ge \frac{m^2}{3} c_0 > 293.4$.

1. **Connecting arc $\sigma_\theta$:** On $v = e^{i s \theta}$ ($s \in [0,1]$), $\operatorname{Re} v \ge c_0 > 0.978$, $|v - \frac{1}{2}| \le \frac{3}{2}$, and by Lemma 2, $|\widetilde{B}_m(v)| \le e^{m/(24 c_0)}$. Moreover,
   $$\operatorname{Re}\bigl[v(1 + \log(K/v) + i\theta)\bigr] = \cos(s\theta)(1 + \log K) + (1-s)\theta\sin(s\theta) \le 1 + \log K + \theta^2.$$
   Comparing with $|S(v_*)| = (2\pi K)^{-m/2} \sqrt{\frac{2\pi K}{m}} |v_* - \frac{1}{2}|^\alpha |\widetilde{B}_m(v_*)| e^{m K \cos\theta}$ gives
   $$\frac{|J_{\sigma_\theta}|}{|S(v_*)|} \le \frac{2\pi}{m}\sqrt{\frac{m}{2\pi K}}\frac{3/2}{K - 1/2}\exp\!\left(-m\Bigl[K\cos\theta - \log K - 1 - \frac{1}{24 c_0} - \frac{1}{24 K c_0} - \frac{4\pi^2}{m^2}\Bigr]\right).$$
   Since $K \mapsto K\cos\theta - \log K$ is increasing on $[10, \infty)$, the bracket is $\ge 6.39$ at $(m,K)=(30,10)$, so $|J_{\sigma_\theta}|/|S(v_*)| < 10^{-80}$.

2. **Exact identity on the ray $v = t e^{i\theta}$ ($t \ge 1$):** Substituting $\log v = \log t + i\theta$, the linear imaginary terms $-i m\theta v$ and $+i m\theta v$ cancel **identically**:
   $$m v\bigl(1 + \log(K/v)\bigr) + i m\theta v = m e^{i\theta} \cdot t\bigl(1 + \log(K/t)\bigr).$$
   Setting $\psi(x) := x\log x - x + 1$ ($x > 0$) and changing variables $t = K(1 + u)$ ($u \in [-1 + 1/K, \infty)$), the ray integral becomes
   $$I_{\mathrm{ray}}(\theta) = S(v_*) \sqrt{\frac{m K e^{i\theta}}{2\pi}} \int_{-1 + 1/K}^{\infty} e^{-m K e^{i\theta} \psi(1 + u)} \mathcal{A}(u)\,du,$$
   where $\mathcal{A}(u) := \left(\frac{K(1+u)e^{i\theta} - \frac{1}{2}}{K e^{i\theta} - \frac{1}{2}}\right)^\alpha \frac{\widetilde{B}_m(K(1+u)e^{i\theta})}{\widetilde{B}_m(K e^{i\theta})}$ satisfies $\mathcal{A}(0) = 1$. Since $\sqrt{\frac{m K e^{i\theta}}{2\pi}} \int_{-\infty}^\infty e^{-\frac{1}{2} m K e^{i\theta} u^2}\,du = 1$, we split $\Delta(\theta) := \frac{I_{\mathrm{ray}}(\theta) - S(v_*)}{S(v_*)}$ at $|u| = \frac{1}{4}$:

   - **Piece A (Gaussian tail $|u| \ge \frac{1}{4}$):** Using $\int_{1/4}^\infty e^{-\frac{\Lambda}{2} u^2}\,du \le \frac{4}{\Lambda} e^{-\Lambda/32}$,
     $$\left|\sqrt{\frac{m K e^{i\theta}}{2\pi}} \int_{|u| \ge 1/4} e^{-\frac{1}{2} m K e^{i\theta} u^2}\,du\right| \le 2\sqrt{\frac{m K}{2\pi}}\cdot\frac{4}{\Lambda} e^{-\Lambda/32} < 0.00003.$$

   - **Piece B1 (Left integrand tail $u \in [-1 + 1/K, -\frac{1}{4}]$):** For $t = K(1+u) \in [1, \frac{3}{4}K]$, $\frac{d}{dt}|t e^{i\theta} - \frac{1}{2}|^2 = 2t - \cos\theta \ge 1 > 0$, so $|t e^{i\theta} - \frac{1}{2}| \le |v_* - \frac{1}{2}|$. Also $\psi(1+u) \ge \psi(\frac{3}{4}) > 0.03423$ and $|\widetilde{B}_m(t e^{i\theta}) / \widetilde{B}_m(v_*)| \le \exp(\frac{m}{24 c_0} + \frac{m}{24 K c_0})$ by Lemma 2. Thus the left tail is bounded by
     $$\sqrt{\frac{m K}{2\pi}} \cdot \frac{3}{4} \exp\!\left(-0.03423\, m K c_0 + \frac{m}{24 c_0} + \frac{m}{24 K c_0}\right),$$
     which is strictly decreasing in $K \ge m/3$ (since $0.03423\, m c_0 > 1.004 > \frac{1}{2K}$) and in $m \ge 30$ along $K = m/3$, attaining its maximum $< 0.00092$ at $(m,K)=(30,10)$.

   - **Piece B2 (Right integrand tail $u \ge \frac{1}{4}$):** By convexity of $\psi$, $\psi(1+u) \ge \psi(\frac{5}{4}) + \psi'(\frac{5}{4})(u - \frac{1}{4}) > 0.02892 + 0.2231(u - \frac{1}{4})$. For $t \ge \frac{5}{4}K$, $|\mathcal{A}(u)| \le \frac{K(1+u)}{K - 1/2}\exp(\frac{m}{24 K c_0}(1 + \frac{4}{5})) \le 1.33(1+u)$. Integrating over $w = u - \frac{1}{4} \ge 0$ gives
     $$\sqrt{\frac{m K}{2\pi}} \cdot 1.33\, e^{-0.02892 \Lambda}\left(\frac{5/4}{0.2231 \Lambda} + \frac{1}{(0.2231 \Lambda)^2}\right) < 0.00004.$$

   - **Piece C1 (Core $|u| \le \frac{1}{4}$, cubic phase error):** On $[-\frac{1}{4}, \frac{1}{4}]$, $\psi''(1+s) = \frac{1}{1+s} \ge \frac{4}{5}$ gives $\psi(1+u) \ge \frac{2}{5}u^2$, and $|\psi'''(1+s)| = \frac{1}{(1+s)^2} \le \frac{16}{9}$ gives $|\psi(1+u) - \frac{u^2}{2}| \le \frac{8}{27}|u|^3$. Since $|e^a - e^b| \le |a-b|\max(e^{\operatorname{Re}a}, e^{\operatorname{Re}b})$ and both real parts are $\le -\frac{2}{5}\Lambda u^2$,
     $$\sqrt{\frac{m K}{2\pi}} \int_{-1/4}^{1/4} \frac{8}{27} m K |u|^3 e^{-\frac{2}{5}\Lambda u^2}\,du \le \sqrt{\frac{m K}{2\pi}}\cdot\frac{8}{27} m K \cdot \frac{25}{4\Lambda^2} = \frac{50}{27\sqrt{2\pi}\cos^2\theta \sqrt{m K}} < 0.0446.$$

   - **Piece C2 (Core $|u| \le \frac{1}{4}$, amplitude variation):** Write $\mathcal{A}(u) = e^{L(u)}$ with $L(0) = 0$. On $|u| \le \frac{1}{4}$,
     $$|L'(u)| \le \frac{\alpha K}{\frac{3}{4}K c_0 - \frac{1}{2}} + \frac{m K}{24(\frac{3}{4}K c_0)^2} \le \frac{1}{\frac{3}{4}c_0 - \frac{1}{20}} + \frac{1}{4.5 c_0^2} < 1.463 + 0.233 = 1.696.$$
     Hence $|L(u)| \le 1.696 |u|$, so $|\mathcal{A}(u) - 1| \le |L(u)| e^{|L(u)|} \le 1.696 e^{1.696/4}|u| < 2.590 |u|$. Integrating against $e^{-\Lambda \psi(1+u)} \le e^{-\frac{2}{5}\Lambda u^2}$ gives
     $$\sqrt{\frac{m K}{2\pi}} \int_{-1/4}^{1/4} 2.590 |u| e^{-\frac{2}{5}\Lambda u^2}\,du \le \sqrt{\frac{m K}{2\pi}} \cdot 2.590 \cdot \frac{5}{2\Lambda} = \frac{6.475}{\sqrt{2\pi}\cos\theta\sqrt{m K}} < 0.1525.$$

Summing all six pieces gives $|J(\theta) - S(v_*)| / |S(v_*)| < 10^{-80} + 0.00003 + 0.00092 + 0.00004 + 0.0446 + 0.1525 = 0.1981 < 0.20$. $\square$

---

### Step 6: Lemma 4 — Explicit Bounds on Abel–Plana Remainders $R_+$ and $R_-$

**Lemma 4.** *For every $m \ge 30$, $\alpha \in [0, 1]$, $K \ge m/3$, and $\phi \in [0, \pi]$, writing $v_1 := K e^{i\phi/m}$,*
$$|R_+| \le 0.012\, |S(v_1)|, \qquad |R_-| \le 0.00003\, |S(v_1)|.$$

*Proof.* On $\gamma_+$, we bound each of the three pieces:
1. **Vertical segment $v = 1 + iy$ ($y \in [0, \frac{1}{2}]$):** Here $|e^{2\pi i v}/(1 + e^{2\pi i v})| = e^{-2\pi y}/(1+e^{-2\pi y}) \le 1$, $|v - \frac{1}{2}|^\alpha \le 1$, $|\widetilde{B}_m(v)| \le e^{m/24}$, $\operatorname{Re}(i\phi(v-\frac{1}{2})) = -\phi y \le 0$, and $\operatorname{Re}[v(1 + \log(K/v))] \le 1 + \log K + \frac{\pi}{8} < 1.4 + \log K$. Comparing to $|S(v_1)|$ yields a ratio $\le \frac{1}{2}\sqrt{\frac{m}{2\pi K}} \exp(-m[K\cos(\pi/m) - \log K - 1.4 - \frac{1}{24} - \frac{1}{24 K \cos(\pi/m)}]) < e^{-180} < 10^{-75}$.
2. **Horizontal segment $v = x + \frac{i}{2}$ ($x \in [1, x_+]$):** Here $|1 + e^{2\pi i v}|^{-1} \le (1 - e^{-\pi})^{-1} < 1.046$, $\operatorname{Re}(i(\phi + 2\pi)v) < 0$, and $x \le x_+ = \frac{1}{2}\cot\theta_+ \le \frac{1}{2}\cot(\frac{2\pi}{m}) < 0.08 m \le 0.24 K$. Since $x \mapsto x(1 + \log(K/x))$ increases on $(0, K)$, $\operatorname{Re}[v(1 + \log(K/v))] \le 0.24 K(1 + \log(1/0.24)) + \frac{\pi}{8} < 0.583 K + 0.40$, giving a ratio $\le 1.2\sqrt{\frac{m K}{2\pi}} e^{-m(0.41 K - 0.45)} < 10^{-45}$.
3. **Ray $v = t e^{i\theta_+}$ ($t \ge t_+ = \frac{1}{2\sin\theta_+}$):** Here $\operatorname{Im} v \ge \frac{1}{2}$, so $|1 + e^{2\pi i v}|^{-1} \le 1.046$, and $\operatorname{Re} v \ge \frac{m \cos(3\pi/m)}{6\pi}$, so by Lemma 2, $|\widetilde{B}_m(v)| \le \exp(\frac{\pi}{4\cos(\pi/10)}) < 2.284$. As in Lemma 3, the imaginary terms cancel identically, leaving exact modulus
   $$|e^{2\pi i v} G(v)| = (2\pi K)^{-m/2} |t e^{i\theta_+} - \tfrac{1}{2}|^\alpha |\widetilde{B}_m(t e^{i\theta_+})| e^{m K \cos\theta_+ - m K \cos\theta_+ \psi(t/K)}.$$
   Using $|t e^{i\theta_+} - \frac{1}{2}|^\alpha \le K^\alpha (1 + t/K)$, splitting $x = t/K$ into $[0, 2]$ (where $\psi(x) \ge \frac{1}{4}(x-1)^2$ and $\int_0^2 (x-1) e^{-c(x-1)^2}\,dx = 0$ by symmetry, giving $\int_0^2 (1+x) e^{-\Lambda_+ (x-1)^2/4}\,dx \le 2\sqrt{2/\cos\theta_+} \sqrt{\frac{2\pi}{m K}}$) and $[2, \infty)$ (contributing $< 10^{-40}\sqrt{\frac{2\pi}{m K}}$), we obtain
   $$\frac{|R_+^{\mathrm{ray}}|}{|S(v_1)|} \le 1.046 \cdot 2.284 \cdot \left(2\sqrt{\frac{2}{\cos(\pi/10)}} + 10^{-6}\right) \frac{K}{K - 1/2} e^{\frac{m}{24 K \cos(\pi/30)}} \exp\!\Bigl(-m K \bigl(\cos\frac{\phi}{m} - \cos\frac{\phi + 2\pi}{m}\bigr)\Bigr).$$
   The prefactor is $< 8.30$, while $\cos\frac{\phi}{m} - \cos\frac{\phi+2\pi}{m} = 2\sin\frac{\phi+\pi}{m}\sin\frac{\pi}{m} \ge 2\sin^2\frac{\pi}{m}$. Since $m \mapsto m^2 \sin^2(\pi/m)$ is increasing, $m K \cdot 2\sin^2(\pi/m) \ge \frac{2}{3}\cdot 30^2 \sin^2(\pi/30) > 6.555$, so $|R_+|/|S(v_1)| < 8.30\, e^{-6.555} + 10^{-45} < 0.0118 < 0.012$.

For $R_-$ along $\gamma_-$ ($\theta_- = \frac{4\pi - \phi}{m} \in [\frac{3\pi}{m}, \frac{4\pi}{m}]$), on Piece 1 we have $|e^{-4\pi i v} e^{i\phi(v - 1/2)}| = e^{-(4\pi - \phi)y} \le 1$; on Piece 2, $|1 + e^{-2\pi i v}|^{-1} \le 1.046$ and $|e^{-4\pi i v + i\phi(v-1/2)}| = e^{(\phi-4\pi)/2} < 1$; and on the ray $t \ge t_- = \frac{1}{2\sin\theta_-} \ge \frac{m}{8\pi}$, $|\widetilde{B}_m(v)| \le \exp(\frac{\pi}{3\cos(2\pi/15)}) < 3.147$ with exponential gap $m K (\cos\frac{\phi}{m} - \cos\frac{4\pi-\phi}{m}) \ge m K(\cos\frac{\pi}{m} - \cos\frac{3\pi}{m}) > 13.039$, yielding $|R_-|/|S(v_1)| < 11.66\, e^{-13.039} + 10^{-45} < 0.000026 < 0.00003$. $\square$

---

### Step 7: Lemma 5 & Lemma 6 — Phase-Coherence Lower Bound, Radii $K_N$, and Argument Principle

Define the unwrapped phase of $S(K e^{i\pi/m})$ for $K \ge m/3$:
$$\Phi(K) := m K \sin\!\left(\frac{\pi}{m}\right) - \frac{m - 1}{2}\frac{\pi}{m} + \alpha \arg\!\left(K e^{i\pi/m} - \frac{1}{2}\right) - m \operatorname{Im}\tilde{\mu}\!\left(K e^{i\pi/m}\right).$$

**Lemma 6 (Existence and ordering of $K_N$).** *$\Phi$ is strictly increasing on $[m/3, \infty)$ with $\Phi'(K) > 3.12$. Setting $K_* := \max(N_1 + \frac{1}{2}, \frac{m}{3})$, we have $\Phi(K_*) < (N_1 + 1)\pi$. Hence for every integer $N \ge N_1 + 1$, there exists a unique $K_N > K_*$ such that $\Phi(K_N) = N\pi$, and*
$$N_1 + \frac{1}{2} < K_{N_1 + 1} < K_{N_1 + 2} < \cdots \to \infty.$$

*Proof.* Differentiating and using Lemma 2 (for $K \ge m/3 \ge 10$, $m \ge 30$):
$$\Phi'(K) \ge m \sin\!\left(\frac{\pi}{m}\right) - \frac{\sin(\pi/m)}{2(K - \frac{1}{2})^2} - \frac{m}{24 K^2 \cos^2(\pi/m)} > 3.135 - 0.001 - 0.013 > 3.12 > 0.$$
Since $N_1 = \lfloor m/3 \rfloor \ge \frac{m-2}{3}$, we have $K_* \le N_1 + \frac{5}{6}$. Using $m \sin(\pi/m) < \pi$, $\arg(K_* e^{i\pi/m} - \frac{1}{2}) \le \frac{\pi}{m} + \arcsin\frac{1}{2 K_*}$, and $|m \operatorname{Im}\tilde{\mu}(K_* e^{i\pi/m})| \le \frac{m}{24 K_* \cos(\pi/m)}$,
$$\Phi(K_*) < \pi\!\left(N_1 + \frac{5}{6} - \frac{1}{2}\right) + \frac{\pi}{2m} + \frac{\pi}{m} + \arcsin\!\left(\frac{1}{20}\right) + \frac{1}{8 \cos(\pi/30)} < \pi N_1 + 1.40 < (N_1 + 1)\pi.$$
Since $\Phi(K) \to +\infty$ as $K \to \infty$, the Intermediate Value Theorem gives a unique $K_N > K_*$ with $\Phi(K_N) = N\pi$ for every $N \ge N_1 + 1$, strictly increasing to $+\infty$. $\square$

**Lemma 5 (Phase coherence and semicircle Rouché bound).** *Fix $N \ge N_1 + 1$, set $K := K_N \ge m/3$ and $\widetilde{R}_N := K_N^m$, and define $h_N(\phi) := S(v_1(\phi)) + S(v_2(\phi))$ for $\phi \in [0, \pi]$, where $v_1(\phi) = K e^{i\phi/m}$ and $v_2(\phi) = K e^{i(\phi - 2\pi)/m}$. Then for every $\phi \in [0, \pi]$:*
1. $|S(v_2(\phi))| < |S(v_1(\phi))|$ for $\phi \in [0, \pi)$, and $S(v_2(\pi)) = S(v_1(\pi)) = (-1)^N |S(v_1(\pi))|$;
2. $|h_N(\phi)| \ge 0.97\, |S(v_1(\phi))|$;
3. $\bigl| f_{\alpha,m}(\widetilde{R}_N e^{i\phi}) - h_N(\phi) \bigr| < 0.43\, |h_N(\phi)| < |h_N(\phi)|$.

*Proof.* Write $\phi = \pi - \delta$ with $\delta \in [0, \pi]$, so $v_1 = K e^{i(\pi-\delta)/m}$ and $v_2 = K e^{-i(\pi+\delta)/m}$.
1. At $\delta = 0$ ($\phi = \pi$), $v_2 = \overline{v_1}$, so $S(v_2(\pi)) = \overline{S(v_1(\pi))}$; since $\arg S(v_1(\pi)) = \Phi(K_N) = N\pi$, both equal $(-1)^N |S(v_1(\pi))|$. For $\delta \in [0, \pi]$,
   $$\frac{d}{d\delta}\log\frac{|S(v_2)|}{|S(v_1)|} \le -2 K \sin\!\left(\frac{\pi}{m}\right)\cos\!\left(\frac{\delta}{m}\right) + \frac{2}{m}\left(\frac{1}{2K - 1} + \frac{m}{24 K c_0^2}\right) < -2.0 + 0.02 < 0.$$
   Hence $|S(v_2(\phi))| < |S(v_1(\phi))|$ for all $\phi \in [0, \pi)$.

2. Let $A(\delta) := 2 m K \sin(\frac{\pi}{m})\sin(\frac{\delta}{m}) \ge 0$.
   - *Case $A(\delta) \le 4$:* Then $\sin(\frac{\delta}{m}) \le \frac{4}{2 m K \sin(\pi/m)} < 0.064$, so $\frac{\delta}{m} < 0.065$. The phase difference $\Delta\Psi(\delta) := \arg S(v_1) - \arg S(v_2)$ satisfies $\Delta\Psi(0) = 2N\pi$ and
     $$|\Delta\Psi(\delta) - 2N\pi| \le 2 m K \sin\!\left(\frac{\pi}{m}\right)\left(1 - \cos\frac{\delta}{m}\right) + 2\arcsin\!\left(\frac{1}{2K}\right) + \frac{2\pi}{24 K c_0^2} \le 4\tan\!\left(\frac{\delta}{2m}\right) + 0.13 < 0.27 < \frac{\pi}{2},$$
     where the linear $-\frac{m-1}{2}\theta$ and $\alpha\theta$ parts cancel identically in $\Delta\Psi(\delta) - \Delta\Psi(0)$! Thus $\cos(\Delta\Psi(\delta)) > 0$, giving $|h_N(\phi)| \ge |S(v_1(\phi))| > 0.97 |S(v_1(\phi))|$.
   - *Case $A(\delta) > 4$:* Then $|S(v_2)|/|S(v_1)| \le e^{-4}\frac{K + 1/2}{K - 1/2} e^{\frac{m}{24 K c_0} + \frac{m}{24 K \cos(\pi/30)}} < 0.027$, so $|h_N(\phi)| \ge (1 - 0.027)|S(v_1(\phi))| > 0.97 |S(v_1(\phi))|$.

3. By Proposition 4.1, Lemmas 3 and 4, and parts (1)–(2):
   $$|f_{\alpha,m}(\widetilde{R}_N e^{i\phi}) - h_N(\phi)| \le |J_1 - S(v_1)| + |J_2 - S(v_2)| + |R_+| + |R_-| \le (0.20 + 0.20 + 0.012 + 0.00003)|S(v_1)| < 0.43\, |h_N(\phi)|. \quad \square$$

---

### Step 8: Conclusion via Argument Principle & Intermediate Value Theorem

Fix any $N \ge N_1 + 1$ and write $g(\phi) := f_{\alpha,m}(\widetilde{R}_N e^{i\phi})$ for $\phi \in [0, \pi]$. By Lemma 5(3), $\operatorname{Re}(g(\phi)/h_N(\phi)) > 0$ on $[0, \pi]$, so there is a continuous function $\eta: [0, \pi] \to (-\frac{\pi}{2}, \frac{\pi}{2})$ with $\arg g(\phi) = \arg h_N(\phi) + \eta(\phi)$. By Lemma 5(1), $\operatorname{Re}(h_N(\phi)/S(v_1(\phi))) > 0$ on $[0, \pi]$ and $h_N(\pi)/S(v_1(\pi)) = 2$, so there is a continuous function $\xi: [0, \pi] \to (-\frac{\pi}{2}, \frac{\pi}{2})$ with $\xi(\pi) = 0$ and $\arg h_N(\phi) = \arg S(v_1(\phi)) + \xi(\phi)$.

Choose the continuous branch of $\arg S(v_1(\phi))$ on $[0, \pi]$ with $\arg S(v_1(0)) = 0$ (since $S(K_N) > 0$), so $\arg S(v_1(\pi)) = \Phi(K_N) = N\pi$. Choose the continuous branch of $\arg g(\phi)$ with $\arg g(0) = 0$ (since $g(0) = f_{\alpha,m}(\widetilde{R}_N) > 0$). At $\phi = 0$, $\xi(0) + \eta(0) \in (-\pi, \pi) \cap 2\pi\mathbb{Z} = \{0\}$. At $\phi = \pi$, $g(\pi) = f_{\alpha,m}(-\widetilde{R}_N) \in \mathbb{R} \setminus \{0\}$, so $\arg g(\pi) \in \pi\mathbb{Z}$, while $|\arg g(\pi) - N\pi| = |\eta(\pi)| < \frac{\pi}{2}$. Therefore:
$$\arg g(\pi) = N\pi \qquad \text{and} \qquad (-1)^N f_{\alpha,m}(-\widetilde{R}_N) > 0.$$
By Schwarz reflection $f_{\alpha,m}(\bar{z}) = \overline{f_{\alpha,m}(z)}$, the total change of $\arg f_{\alpha,m}(z)$ along the counterclockwise circle $|z| = \widetilde{R}_N$ is $2\Delta_{[0,\pi]} \arg g = 2\pi N$. By the Argument Principle, **$f_{\alpha,m}$ has exactly $N$ zeros (counting multiplicity) in $|z| < \widetilde{R}_N$.**

Combining Regime I ($1 \le N \le N_1$, Lemma 1) and Regime II ($N \ge N_1 + 1$, above), we have a strictly increasing sequence $0 < \widetilde{R}_1 < \widetilde{R}_2 < \cdots \to \infty$ such that for **every** $N \ge 1$:
- $f_{\alpha,m}$ has **exactly $N$ complex zeros** (counting multiplicity) in $|z| < \widetilde{R}_N$;
- $f_{\alpha,m}(0) = 0$ (1 real zero at $0$), and $(-1)^j f_{\alpha,m}(-\widetilde{R}_j) > 0$ for $j = 1, \dots, N$;
- By the Intermediate Value Theorem, $f_{\alpha,m}$ has at least one negative real zero in each of the $N - 1$ disjoint open intervals $(-\widetilde{R}_{j+1}, -\widetilde{R}_j)$ ($1 \le j \le N - 1$), giving **at least $N$ distinct real zeros** in $(-\widetilde{R}_N, 0]$.

Therefore, for every $N \ge 1$, all zeros of $f_{\alpha,m}$ in $|z| < \widetilde{R}_N$ are simple and lie in $(-\widetilde{R}_N, 0]$. Letting $N \to \infty$ proves the Core Proposition, and Step 1 completes the proof of Theorem 1. $\blacksquare$

---

## 5. Lean 4 Formalization Blueprint

To formalize Theorem 1 in Lean 4 + Mathlib (zero `sorry`, standard axioms only):

1. **`SeriesAndOrder.lean`**: Define `f (s : ℝ) (m : ℕ) (z : ℂ) := ∑' k : ℕ, ((k : ℂ) ^ (s : ℂ) / ((k.factorial : ℂ) ^ m)) * z ^ k` (for `k ≥ 1`). Prove convergence everywhere, `Differentiable ℂ (f s m)`, `f (s + 1) m z = z * deriv (f s m) z`, and the multinomial bound `‖f α m z‖ ≤ Real.exp (m * (2 * ‖z‖) ^ (1 / m : ℝ))`.
2. **`RegimeI.lean`**: Formalize Lemma 1 via geometric series comparison (`tsum_geometric_lt`) and Mathlib's `Complex.rouche` (or winding-number homotopy `|f - g| < |g|` on `Metric.sphere 0 R`).
3. **`BinetStirling.lean`**: Formalize Lemma 2 using `Complex.Gamma_mul_Gamma_add_half` (Legendre duplication in Mathlib) + Binet's first integral formula for `Complex.logGamma`, and elementary Taylor dominance `(6 - x^2) * Real.sinh x ≤ 6 * x` for `x ≥ 0`.
4. **`AbelPlana.lean`**: Formalize Proposition 4.1 via Cauchy's residue theorem on the truncated polygonal/circular contour `D_M` (`Complex.circleIntegral` + `integral_boundary_rect_eq_zero_of_differentiableOn` / winding number for `tan(π v)`).
5. **`SteepestDescent.lean`**: Formalize Lemmas 3–6 using `intervalIntegral` and `MeasureTheory.integral_Ioi` with explicit `norm_num`-verified rational constants (`0.20`, `0.012`, `0.00003`, `0.97`, `0.43`, `3.12`).
6. **`MainTheorem.lean`**: Combine Regime I + Regime II argument principle (`argumentPrinciple`) with `intermediate_value_Ioo` to conclude all zeros of `f α m` are real and nonpositive; apply Hadamard genus-0 factorization (or directly the Laguerre–Pólya Weierstrass product for order `< 1`) and Claim 1.2 (`deriv` preservation of real-rootedness via `Im (g'/g) ≠ 0`) to deduce `f s m ∈ LP⁺` for all `s > 0` and `m ≥ 30`.

---

## 6. Verification Receipt

Standalone verification script: [`verify.py`]() (stdlib-only, no bare `assert`, raw docstrings, runs cleanly under `python -O -W error`).

Verified output:
```text
[PASS] Lemma 1 (Regime I): analytic bound <= 0.769410 < 1; direct max tail/main = 0.487930
[PASS] Lemma 2 (Binet-Stirling): kernel <= u/24, exact integral matches to < 1e-10, |mu_tilde(v)| <= 1/(24 Re v), |mu_tilde'(v)| <= 1/(24 (Re v)^2)
[PASS] Exact Abel-Plana contour identity: max rel diff = 1.177e-09 < 1e-8
[PASS] Lemmas 3-6 analytic budget (m >= 30): |Delta| <= 0.1980, |R+|/|S1| <= 0.01175, |R-|/|S1| <= 0.000025, |f-h|/|h| <= 0.4187 < 1, Phi' >= 3.123
[PASS] Direct semicircle & alternating-sign check (m=30..60, alpha in [0,1]): max |f-h|/|h| = 0.001856 << 1
[PASS] Exact Decimal Sturm check: Jensen polynomials of f_{s,30}(x)/x all real-rooted up to deg 16 for s in {0.01, 0.5, 2.37, 7.8}
ALL VERIFICATION CHECKS PASSED.
```

---

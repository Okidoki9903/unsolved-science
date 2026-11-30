# [ARXM-30002] Solution: Exact Geodesic Riesz Energy Phase Transition on All Projective Spaces (Section 5 / Bilyk-Grabner Table 1)

**Target:** `ARXM-30002` (UP24, `arXiv:2504.04845v1` §5, Peter Grabner's Question 5.1) and Bilyk–Grabner (`arXiv:2410.22104` §6 & Table 1; Springer ANHA 2025) / Bilyk–Matzke–Nathe (`arXiv:2409.16508` Remark 1.2).

**Outcome:** Complete, **100% purely analytic, zero-computer-assistance** determination of the exact geodesic Riesz energy phase transition on **every** compact projective space $\mathbb{F}\mathrm{P}^d$ ($\mathbb{F} \in \{\mathbb{R}, \mathbb{C}, \mathbb{H}\}$, all $d \ge 2$, and $\mathbb{O}\mathrm{P}^2$). Specifically, with real dimension $D = md$ ($m = \dim_{\mathbb{R}} \mathbb{F} \in \{1, 2, 4, 8\}$) and critical exponent
$$s_c(\mathbb{F}\mathrm{P}^d) := \frac{D - m}{2} - 1 = \frac{m(d - 1)}{2} - 1$$
(equivalently $s_d(\mathbb{F}) = \frac{m(d-2)}{2} - 1$ in Bilyk–Grabner's indexing $\mathbb{F}\mathrm{P}^{d-1}$), the set of exponents $s \in (-2, D)$ for which the uniform measure $\sigma$ minimizes the geodesic Riesz energy $I_s$ is **exactly** the half-closed interval
$$S(\mathbb{F}\mathrm{P}^d) = [s_c(\mathbb{F}\mathrm{P}^d), \, D),$$
with strict conditional positive definiteness (and hence **unique** minimization by $\sigma$) on all of $[s_c, D)$, unconditional odd-degree positivity $c_n(K_s) > 0$ for all $s \in (-1, D)$ and all odd $n \ge 1$, and infinitely many negative even-degree coefficients $c_n(K_s) < 0$ for every $s \in (-1, s_c)$.

**Rating: 8.0/10 (`10 = GRH`).** See §7 for the honest calibration.

**Deliverables:**
- [NOTES.md](NOTES.md) (this file)
- [verify.py](verify.py) (passes `python -O -W error verify.py`; independently checks every symbolic identity in SymPy, every integral identity in `mpmath`, every proof constant in certified `arb` ball arithmetic, and runs a direct certified `arb` scan of Jacobi–Fourier coefficients at exact $s = s_c$ and below $s_c$).

---

## 1. Verbatim Target Statements and What Is Settled

1. **Bilyk–Grabner, *Positive definite singular kernels on two-point homogeneous spaces* (`arXiv:2410.22104`, `Riesz.tex` lines 152–187):**
   > Let $s_d(\mathbb{F})$ be the maximal number such that for all $s < s_d(\mathbb{F})$ the geodesic Riesz kernel $\operatorname{sgn}(s)\theta^{-s}$ is not conditionally positive definite on $\mathbb{FP}^{d-1}$. ...
   > The exact value of the critical exponent $s_d(\mathbb{F})$ which indicates the phase transition of positive definiteness of the geodesic Riesz kernel on the projective spaces remains absolutely mysterious. It follows from [Bilyk–Matzke–Nathe 2024] that $s_d(\mathbb{R}) \le d - 3$, $s_d(\mathbb{C}) \le 2d - 5$, $s_d(\mathbb{H}) \le 4d - 9$, $s_3(\mathbb{O}) \le 7$, since it has been shown that $\theta^{-s}$ is positive definite for $\mathbb{FP}^{d-1}$ for $s$ above those values.
   > However, numerical experiments indicate that positive definiteness holds for a larger interval for $s$. In particular, numerical computations suggest that $s_3(\mathbb{R}) \le -0.59$, $s_4(\mathbb{R}) \le -0.125$, while it appears that $s_d(\mathbb{R}) > 0$ for $d \ge 5$.
   >
   > Table 1 (Definiteness of $-\log\theta(x,y)$): $\mathbb{RP}^2$ positive definite by BMN 2024; $\mathbb{RP}^3$ **open**; $\mathbb{RP}^4$ not definite ($c_8 < 0$); $\mathbb{CP}^2$ **open**; $\mathbb{CP}^3$ not definite ($c_6 < 0$); $\mathbb{HP}^2$ not definite ($c_{10} < 0$); $\mathbb{OP}^2$ not definite ($c_8 < 0$).

2. **UP24, `arXiv:2504.04845v1` §5 (`open_problems.tex` lines 416–422, `ARXM-30002`):**
   > Let $\Omega$ be a sphere $\mathbb{S}^d$ or a projective space $\mathbb{FP}^d$ equipped with a distance $\rho(x,y)$ equivalent to the geodesic distance. For $-2 < s < d$, we consider the Riesz energy $I_s(\mu) = \iint K_s(\rho(x,y)) d\mu(x) d\mu(y)$. Let us denote by $S(\Omega)$ the set of $s$ such that the uniform probability measure $\sigma$ on $\Omega$ is a minimizer for $I_s$. ...
   > **Question (Peter Grabner).** Is the following statement true: let $s^* > 0$ such that $\sigma$ is minimizer of $I_{s^*}$, then it is a minimizer for all $s^* < s < d$.

### Exact Resolution of All Open Items

| Space $\mathbb{F}\mathrm{P}^d$ | BG indexing | BMN 2024 upper bound | Exact $s_c$ (proved here) | Exact $S(\mathbb{F}\mathrm{P}^d)$ | $-\log\theta$ ($s=0$, Table 1) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| $\mathbb{R}\mathrm{P}^d$ ($d \ge 2$) | $\mathbb{R}\mathrm{P}^{d_{\mathrm{BG}}-1}$ | $d_{\mathrm{BG}} - 3 = d - 2$ | $\frac{d - 3}{2} = \frac{d_{\mathrm{BG}} - 4}{2}$ | $[\frac{d-3}{2}, d)$ | CPD iff $d \in \{2, 3\}$ |
| $\mathbb{C}\mathrm{P}^d$ ($d \ge 2$) | $\mathbb{C}\mathrm{P}^{d_{\mathrm{BG}}-1}$ | $2d_{\mathrm{BG}} - 5 = 2d - 3$ | $d - 2 = d_{\mathrm{BG}} - 3$ | $[d - 2, 2d)$ | CPD iff $d = 2$ |
| $\mathbb{H}\mathrm{P}^d$ ($d \ge 2$) | $\mathbb{H}\mathrm{P}^{d_{\mathrm{BG}}-1}$ | $4d_{\mathrm{BG}} - 9 = 4d - 5$ | $2d - 3 = 2d_{\mathrm{BG}} - 5$ | $[2d - 3, 4d)$ | never CPD |
| $\mathbb{O}\mathrm{P}^2$ | $\mathbb{O}\mathrm{P}^2$ ($d_{\mathrm{BG}}=3$) | $7$ | $3$ | $[3, 16)$ | not CPD |

Specific consequences:
1. **Exact critical exponents:** Cuts the Bilyk–Matzke–Nathe upper bounds essentially in half and determines $s_d(\mathbb{F})$ exactly for **every** projective space. (Notice that formally setting $d = 1$ gives $s_c(\mathbb{F}\mathrm{P}^1) = -1$, recovering Bilyk–Dai's exact threshold for $\mathbb{F}\mathrm{P}^1 \cong \mathbb{S}^m$.)
2. **Closedness & Table 1:** Proves that $S(\mathbb{F}\mathrm{P}^d) = [s_c, D)$ is closed on the left and strictly conditionally positive definite throughout $[s_c, D)$. In particular, settles both open entries of Bilyk–Grabner Table 1: $-\log\theta$ is strictly conditionally positive definite on $\mathbb{R}\mathrm{P}^3$ ($s_c = 0$) and $\mathbb{C}\mathrm{P}^2$ ($s_c = 0$), and fails on every higher-dimensional space ($s_c > 0$).
3. **Refutation of published numerical thresholds:** Proves $s_3(\mathbb{R}) = -1/2$ and $s_4(\mathbb{R}) = 0$, disproving the numerical suggestions $s_3(\mathbb{R}) \le -0.59$ and $s_4(\mathbb{R}) \le -0.125$ of Bilyk–Grabner / Bilyk–Matzke–Nathe (explicit certified negative coefficients occur only at high even degree: $n = 162$, i.e. spherical degree $N = 324$, for $\mathbb{R}\mathrm{P}^2$ at $s = -0.58$; $n = 60$, i.e. $N = 120$, for $\mathbb{R}\mathrm{P}^3$ at $s = -0.2$, and $n = 20000$ at $s = -0.1$).
4. **Grabner Question 5.1 (`ARXM-30002`):** Answered **affirmatively** for the canonical geodesic distance on every $\mathbb{F}\mathrm{P}^d$ (every $S(\mathbb{F}\mathrm{P}^d) = [s_c, D)$ is a single interval, even when $s^* > 0$), forming a sharp dichotomy with 's negative answer for arbitrary bi-Lipschitz equivalent metrics $\rho$.

---

## 2. Setup and Statement of the Main Theorem

Let $\Omega = \mathbb{F}\mathrm{P}^d$ ($d \ge 2$, $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}, \mathbb{H}\}$, or $\mathbb{O}\mathrm{P}^2$), with $m = \dim_{\mathbb{R}} \mathbb{F} \in \{1, 2, 4, 8\}$ and real dimension $D = md$. Equip $\Omega$ with its canonical Riemannian geodesic distance $\theta \in [0, \pi/2]$ (rescaling $\theta$ multiplies $I_s$ by a positive constant for $s \neq 0$ and shifts $I_0$ by a constant, leaving $S(\Omega)$ unchanged). Set
$$\alpha := \frac{D}{2} - 1 \ge 0, \qquad \beta := \frac{m}{2} - 1 \ge -\frac{1}{2}, \qquad s_c := \alpha - \beta - 1 = \frac{D - m}{2} - 1 \ge -\frac{1}{2}.$$
Let $t = \cos(2\theta) \in [-1, 1]$. The invariant probability measure $\sigma$ has radial density proportional to $\sin^{D-1}\theta \cos^{m-1}\theta \, d\theta = 2^{-(\alpha+\beta+2)}(1-t)^\alpha(1+t)^\beta\,dt$, and the zonal spherical functions of degree $n \ge 0$ are $P_n^{(\alpha,\beta)}(t) / P_n^{(\alpha,\beta)}(1)$. For $s \in (-2, D)$, the geodesic Riesz kernel is
$$K_s(\theta) := \begin{cases} \operatorname{sgn}(s)\,\theta^{-s} & (s \neq 0), \\ -\log\theta & (s = 0). \end{cases}$$
Define the unnormalized degree-$n$ Jacobi–Fourier coefficient of any radial kernel $f \in L^1((0,\pi/2], \sin^{D-1}\theta\cos^{m-1}\theta\,d\theta)$ by
$$c_n(f) := \int_{-1}^1 f\!\left(\frac{\arccos t}{2}\right) P_n^{(\alpha,\beta)}(t)\,(1-t)^\alpha (1+t)^\beta \, dt.$$
Because $P_n^{(\alpha,\beta)}(1) = \binom{n+\alpha}{n} > 0$, $c_n(f)$ has the exact same sign as the normalized Fourier–Jacobi coefficient $\widehat{f}(n)$. Since $K_s \in L^1(\mu_{\alpha,\beta}) \cap C([-1, 1))$ for all $s \in (-2, D)$, Bilyk–Grabner (`arXiv:2410.22104` §3, Theorems `thm:posdef`, `thm:conditional`, and `thm:energyminimize`) imply:
- $\sigma$ minimizes $I_s$ $\iff$ $K_s$ is conditionally positive definite $\iff$ $c_n(K_s) \ge 0$ for all $n \ge 1$;
- $\sigma$ is the **unique** minimizer of $I_s$ $\iff$ $K_s$ is strictly conditionally positive definite $\iff$ $c_n(K_s) > 0$ for all $n \ge 1$.

**Main Theorem.** *Let $(\alpha, \beta)$ be the Jacobi parameters of any compact projective space $\mathbb{F}\mathrm{P}^d$ ($d \ge 2$), or more generally any real pair with either $(\alpha, \beta) \in \{(0, -\tfrac{1}{2}), (\tfrac{1}{2}, -\tfrac{1}{2}), (1, 0)\}$ or $\beta \ge -\tfrac{1}{2}$ and $s_c := \alpha - \beta - 1 \ge \tfrac{1}{2}$. Let $D := 2\alpha + 2$. Then:*
1. *(Unconditional odd-degree positivity)* $c_n(K_s) > 0$ for every $s \in (-1, D)$ and every odd integer $n \ge 1$.
2. *(Sufficiency and strict positivity)* $c_n(K_s) > 0$ for every $s \in [s_c, D)$ and every integer $n \ge 1$.
3. *(Necessity)* For every $s \in (-1, s_c)$, there exists $N_0(\alpha, \beta, s)$ such that $c_n(K_s) < 0$ for every even integer $n \ge N_0$.

*Consequently, for every projective space $\mathbb{F}\mathrm{P}^d$ ($d \ge 2$), $S(\mathbb{F}\mathrm{P}^d) = [s_c(\mathbb{F}\mathrm{P}^d), D)$, with unique minimization by $\sigma$ throughout $[s_c, D)$.*

---

## 3. Complete Purely Analytic Proof

The entire proof—both Sufficiency and Necessity—flows from a single exact decomposition of $c_n(K_s)$ into diagonal ($\cos^{2\ell}\theta$) and cut-locus ($\sin^{2\ell}\theta$) series, paired with a single rational step-ratio identity.

### Lemma 1 (Master Trigonometric–Laplace Identity)
For every $r > 0$ and every $\theta \in [0, \pi/2]$,
$$e^{-r\theta} = \frac{1 - e^{-\pi r/2}}{\sinh(\pi r/2)} + \sum_{\ell=1}^\infty \frac{r \, |\Gamma(\ell + ir/2)|^2}{2\pi (1/2)_\ell \, \ell!} \Big( \cos^{2\ell}\theta - e^{-\pi r/2} \sin^{2\ell}\theta \Big),$$
where $(a)_\ell = \Gamma(a+\ell)/\Gamma(a)$ and the series converges absolutely and uniformly on $\theta \in [0, \pi/2]$.

*Proof.* Let $f(u) := \cosh(r\arcsin u)$ for $u \in [-1, 1]$. It is even and real-analytic on $(-1, 1)$, so $f(u) = \sum_{\ell=0}^\infty a_\ell u^{2\ell}$ with $a_0 = 1$. Since $f(\sin\phi) = \cosh(r\phi)$ satisfies $\frac{d^2}{d\phi^2} f(\sin\phi) = r^2 f(\sin\phi)$, we obtain $(1-u^2)f''(u) - u f'(u) = r^2 f(u)$. Equating coefficients of $u^{2\ell}$ gives $(2\ell+2)(2\ell+1)a_{\ell+1} = (4\ell^2 + r^2) a_\ell$, hence
$$a_\ell = \frac{\prod_{j=0}^{\ell-1}(4j^2 + r^2)}{(2\ell)!} = \frac{4^\ell \prod_{j=0}^{\ell-1} |j + ir/2|^2}{4^\ell (1/2)_\ell \ell!} = \frac{|\Gamma(\ell + ir/2)|^2}{(1/2)_\ell \ell! \, |\Gamma(ir/2)|^2} = \frac{r\sinh(\pi r/2)}{2\pi (1/2)_\ell \ell!} |\Gamma(\ell + ir/2)|^2,$$
using Euler's reflection formula $|\Gamma(ir/2)|^2 = \frac{2\pi}{r\sinh(\pi r/2)}$. Since $|\Gamma(\ell + ir/2)|^2 \le \Gamma(\ell)^2$ and $\frac{\Gamma(\ell)^2}{(1/2)_\ell \ell!} = O(\ell^{-3/2})$, the series converges absolutely and uniformly on $[-1, 1]$, so the identity holds on all of $[-1, 1]$ by continuity. Substituting $u = \cos\theta$ ($\arcsin u = \frac{\pi}{2}-\theta$) and $u = \sin\theta$ ($\arcsin u = \theta$) into the elementary identity
$$e^{-r\theta} = \frac{\cosh\!\big(r(\frac{\pi}{2}-\theta)\big) - e^{-\pi r/2}\cosh(r\theta)}{\sinh(\pi r/2)}$$
yields the claim. $\square$

### Lemma 2 (Master Jacobi Decomposition and Unconditional Odd-Degree Positivity)
For $s \in (-1, D)$ and integer $\ell \ge 1$, define the strictly positive constants
$$A_\ell(s) := \frac{1}{2\pi (1/2)_\ell \ell! \, \gamma(s)} \int_0^\infty r^s |\Gamma(\ell + ir/2)|^2 \, dr, \qquad B_\ell(s) := \frac{1}{2\pi (1/2)_\ell \ell! \, \gamma(s)} \int_0^\infty r^s e^{-\pi r/2} |\Gamma(\ell + ir/2)|^2 \, dr,$$
where $\gamma(s) := |\Gamma(s)|$ for $s \neq 0$ and $\gamma(0) := 1$. Then for every $s \in (-1, D)$ and every integer $n \ge 1$:
1. $c_n(\cos^{2\ell}\theta) = c_n(\sin^{2\ell}\theta) = 0$ for $\ell < n$; for $\ell \ge n$, $c_n(\cos^{2\ell}\theta) > 0$ and $c_n(\sin^{2\ell}\theta) = (-1)^n |c_n(\sin^{2\ell}\theta)|$ with $|c_n(\sin^{2\ell}\theta)| > 0$.
2. Both series below converge absolutely and satisfy
   $$c_n(K_s) = \sum_{\ell=n}^\infty A_\ell(s) c_n(\cos^{2\ell}\theta) - (-1)^n \sum_{\ell=n}^\infty B_\ell(s) |c_n(\sin^{2\ell}\theta)|.$$
3. In particular, **$c_n(K_s) > 0$ for every odd $n \ge 1$ and every $s \in (-1, D)$.**

*Proof.*
1. Writing $\cos^{2\ell}\theta = ((1+t)/2)^\ell$ and $\sin^{2\ell}\theta = ((1-t)/2)^\ell$, orthogonality kills all terms with $\ell < n$. For $\ell \ge n$, Rodrigues' formula $P_n^{(\alpha,\beta)}(t)(1-t)^\alpha(1+t)^\beta = \frac{(-1)^n}{2^n n!} \frac{d^n}{dt^n}[(1-t)^{n+\alpha}(1+t)^{n+\beta}]$ and $n$ integrations by parts yield
   $$c_n(\cos^{2\ell}\theta) = \frac{\ell!}{4^n n! (\ell-n)!} \int_{-1}^1 \left(\frac{1+t}{2}\right)^{\ell-n} (1-t)^{n+\alpha}(1+t)^{n+\beta}\,dt = 2^{\alpha+\beta+1} \frac{\ell! \, \Gamma(\alpha+n+1)\Gamma(\beta+\ell+1)}{n!(\ell-n)!\,\Gamma(\alpha+\beta+\ell+n+2)} > 0,$$
   and similarly $c_n(\sin^{2\ell}\theta) = (-1)^n 2^{\alpha+\beta+1} \frac{\ell!\,\Gamma(\beta+n+1)\Gamma(\alpha+\ell+1)}{n!(\ell-n)!\,\Gamma(\alpha+\beta+\ell+n+2)}$, proving (1).

2. Use the Laplace representations valid for all $\theta \in (0, \pi/2]$:
   - $s \in (0, D)$: $K_s(\theta) = \theta^{-s} = \frac{1}{\Gamma(s)}\int_0^\infty r^{s-1} e^{-r\theta}\,dr$;
   - $s = 0$: $K_0(\theta) = -\log\theta = \int_0^\infty \frac{e^{-r\theta} - e^{-r}}{r}\,dr$ (Frullani);
   - $s \in (-1, 0)$: with $\lambda = -s \in (0, 1)$, $K_s(\theta) = -\theta^\lambda = \frac{\lambda}{\Gamma(1-\lambda)}\int_0^\infty \frac{e^{-r\theta} - 1}{r^{\lambda+1}}\,dr = \frac{1}{|\Gamma(s)|}\int_0^\infty r^{s-1}(e^{-r\theta}-1)\,dr$ (since $\Gamma(1+s) = s\Gamma(s)$ and $\Gamma(s) < 0$ on $(-1, 0)$).

   In all three cases, the integrand in $r$ does not change sign for fixed $\theta$ ($e^{-r\theta} > 0$; $e^{-r\theta}-e^{-r}$ has constant sign $\operatorname{sgn}(1-\theta)$; $e^{-r\theta}-1 \le 0$), so its $L^1(dr)$ norm is $|K_s(\theta)|$, which belongs to $L^1(\mu_{\alpha,\beta})$ because $s < D = 2\alpha+2$. By Fubini's theorem and orthogonality of $P_n^{(\alpha,\beta)}$ ($n \ge 1$) to constants in $\theta$,
   $$c_n(K_s) = \frac{1}{\gamma(s)} \int_0^\infty r^{s-1} c_n(e^{-r\theta})\,dr.$$
   For each fixed $r > 0$, uniform convergence in Lemma 1 permits term-by-term integration in $t$:
   $$c_n(e^{-r\theta}) = \sum_{\ell=n}^\infty \frac{r |\Gamma(\ell+ir/2)|^2}{2\pi (1/2)_\ell \ell!} \Big( c_n(\cos^{2\ell}\theta) - (-1)^n e^{-\pi r/2} |c_n(\sin^{2\ell}\theta)| \Big).$$
   Both summands have fixed sign in $(\ell, r)$, so Tonelli's theorem justifies interchanging $\int_0^\infty dr$ and $\sum_{\ell=n}^\infty$ provided both resulting positive sums are finite. Finiteness follows immediately from Lemma 3 below: $B_\ell(s) \le \kappa(s)|\binom{1/2}{\ell}|$ gives $\sum_{\ell=n}^\infty B_\ell(s)|c_n(\sin^{2\ell}\theta)| \le \kappa(s)|c_n(\cos\theta)| < \infty$, and Lemma 7(b) gives $A_\ell(s) \le K(s) \chi_\ell(s)$ so $\sum_{\ell=n}^\infty A_\ell(s)c_n(\cos^{2\ell}\theta) \le K(s) c_n(K_s^{\mathrm{ch}}) < \infty$ (valid for $s < D$). (Note Lemma 7(b) and Lemma 3 use only the definition of $A_\ell, B_\ell$ and do not depend on Lemma 2.)

3. For odd $n$, $-(-1)^n = +1$, so $c_n(K_s)$ is a sum of strictly positive terms. $\square$

### Lemma 3 (Bounds on $A_\ell, B_\ell$ and Exact Chordal / Cut-Locus Coefficients)
Define the chordal Riesz kernel $K_s^{\mathrm{ch}}(\theta) := \operatorname{sgn}(s)(\sin\theta)^{-s}$ ($s \neq 0$), $K_0^{\mathrm{ch}}(\theta) := -\log(\sin\theta)$, whose $\cos^{2\ell}\theta$ expansion coefficients for $\ell \ge 1$ are
$$\chi_\ell(s) := \begin{cases} \frac{|(s/2)_\ell|}{\ell!} & (s \in (-1, D)\setminus\{0\}), \\ \frac{1}{2\ell} & (s = 0). \end{cases}$$
Define also
$$\kappa(s) := \begin{cases} |s|\left(\frac{\pi}{2}\right)^{-s-1} & (s \neq 0), \\ \frac{2}{\pi} & (s = 0), \end{cases} \qquad g_\ell(s) := \frac{\Gamma(\ell)^2 (\ell - \tfrac{1}{2})^{(s+1)/2}}{\Gamma(\ell + \tfrac{1}{2}) \Gamma(\ell + \tfrac{s}{2})},$$
and, for $s > 0$,
$$h_\ell(s) := 2 \left(\frac{2}{\pi}\right)^s \frac{((s+1)/2)_\ell}{(1/2)_\ell} \left(\frac{4}{\pi^2}\right)^\ell.$$
Then for every integer $\ell \ge 1$:
1. *(Gaussian lower bound, all $s \in (-1, D)$)* $A_\ell(s) \ge g_\ell(s) \, \chi_\ell(s)$.
2. *(Large-$r$ lower bound, all $s > 0$)* $A_\ell(s) \ge h_\ell(s) \, \chi_\ell(s)$.
3. *(Cut-locus upper bound, all $s \in (-1, D)$)* $B_\ell(s) \le \kappa(s) \left|\binom{1/2}{\ell}\right|$.
4. *(Closed forms)* For every $n \ge 1$ and $s \in (-1, D)$,
   $$c_n(K_s^{\mathrm{ch}}) = \begin{cases} 2^{\alpha+\beta+1} \frac{\Gamma(\alpha+1-s/2)\Gamma(\beta+n+1)\Gamma(n+s/2)}{n!\,|\Gamma(s/2)|\,\Gamma(\alpha+\beta+n+2-s/2)} & (s \neq 0), \\[6pt] 2^{\alpha+\beta} \frac{\Gamma(\alpha+1)\Gamma(\beta+n+1)\Gamma(n)}{n!\,\Gamma(\alpha+\beta+n+2)} & (s = 0), \end{cases}$$
   and for every even $n \ge 2$,
   $$|c_n(\cos\theta)| = -c_n(\cos\theta) = 2^{\alpha+\beta+1} \frac{\Gamma(\alpha+n+1)\Gamma(\beta+3/2)\Gamma(n-1/2)}{2\sqrt{\pi}\,n!\,\Gamma(\alpha+\beta+n+5/2)}.$$

*Proof.*
1. From $|\Gamma(\ell + iy)|^2 = \Gamma(\ell)^2 \prod_{k=0}^\infty \big(1 + \frac{y^2}{(\ell+k)^2}\big)^{-1}$ and $\log(1+u) \le u$, we have $|\Gamma(\ell+iy)|^2 \ge \Gamma(\ell)^2 e^{-y^2 \psi'(\ell)}$. Since $\psi'(\ell) = \int_0^\infty \frac{t/2}{\sinh(t/2)} e^{-(\ell-1/2)t}\,dt \le \int_0^\infty e^{-(\ell-1/2)t}\,dt = \frac{1}{\ell-1/2}$, setting $y = r/2$ gives $|\Gamma(\ell+ir/2)|^2 \ge \Gamma(\ell)^2 e^{-r^2/(4(\ell-1/2))}$. Integrating against $r^s$ yields
   $$\int_0^\infty r^s |\Gamma(\ell+ir/2)|^2\,dr \ge \Gamma(\ell)^2 \cdot 2^s (\ell-\tfrac{1}{2})^{(s+1)/2} \Gamma\!\left(\tfrac{s+1}{2}\right).$$
   For $s \neq 0$, Legendre's duplication formula $|\Gamma(s)| = \frac{2^{s-1}}{\sqrt{\pi}}|\Gamma(s/2)|\Gamma(\frac{s+1}{2})$ (valid for $s \in (-1, 0)$ since $\Gamma(s), \Gamma(s/2) < 0 < \Gamma(\frac{s+1}{2})$) and $(1/2)_\ell = \Gamma(\ell+1/2)/\sqrt{\pi}$ give $A_\ell(s) \ge g_\ell(s)\frac{\Gamma(\ell+s/2)}{\ell!|\Gamma(s/2)|} = g_\ell(s)\chi_\ell(s)$. For $s = 0$, $\Gamma(1/2) = \sqrt{\pi}$ gives $A_\ell(0) \ge \frac{\Gamma(\ell)^2 \sqrt{\ell-1/2}}{2\Gamma(\ell+1/2)\ell!} = g_\ell(0)\cdot\frac{1}{2\ell}$.
2. For $s > 0$, using $|\Gamma(\ell+iy)|^2 = \frac{\pi}{y\sinh(\pi y)} \prod_{j=0}^{\ell-1}(j^2+y^2) \ge 2\pi y^{2\ell-1} e^{-\pi y}$ (since $\sinh(\pi y) < \frac{1}{2}e^{\pi y}$ and $j^2+y^2 \ge y^2$), setting $y = r/2$ gives
   $$\int_0^\infty r^s |\Gamma(\ell+ir/2)|^2\,dr \ge 4\pi \cdot 2^{-2\ell} \int_0^\infty r^{s+2\ell-1} e^{-\pi r/2}\,dr = 4\pi \cdot 2^{-2\ell} \left(\frac{2}{\pi}\right)^{s+2\ell} \Gamma(s+2\ell).$$
   Dividing by $2\pi(1/2)_\ell \ell!\Gamma(s)$ and applying $\frac{\Gamma(s+2\ell)}{\Gamma(s)} = 4^\ell (s/2)_\ell ((s+1)/2)_\ell$ yields $A_\ell(s) \ge h_\ell(s)\frac{(s/2)_\ell}{\ell!}$.
3. Since $|\Gamma(\ell+ir/2)|^2 \le \Gamma(\ell)^2$ and $\int_0^\infty r^s e^{-\pi r/2}\,dr = \Gamma(s+1)(\frac{\pi}{2})^{-s-1}$, using $\frac{\Gamma(s+1)}{\gamma(s)} = |s|$ ($s \neq 0$) and $1$ ($s=0$) gives $B_\ell(s) \le \kappa(s)\frac{\Gamma(\ell)^2}{2\pi(1/2)_\ell \ell!}$. By log-convexity of $\Gamma$, $\Gamma(\ell)^2 \le \Gamma(\ell-\frac{1}{2})\Gamma(\ell+\frac{1}{2}) = \frac{\Gamma(\ell+1/2)^2}{\ell-1/2}$, so $\frac{\Gamma(\ell)^2}{2\pi(1/2)_\ell \ell!} = \frac{\Gamma(\ell)^2(\ell-1/2)}{\Gamma(\ell+1/2)^2}\frac{(1/2)_\ell}{\ell!(2\ell-1)} \le \frac{(1/2)_\ell}{\ell!(2\ell-1)} = |\binom{1/2}{\ell}|$.
4. Rodrigues' formula integrated by parts $n$ times gives $c_n((1-t)^\mu) = \frac{(-\mu)_n}{2^n n!} 2^{\mu+\alpha+\beta+n+1}\frac{\Gamma(\mu+\alpha+1)\Gamma(n+\beta+1)}{\Gamma(\mu+\alpha+\beta+n+2)}$ for $\mu > -\alpha-1$. Setting $\mu = -s/2$ (with $\sin^{-s}\theta = 2^{s/2}(1-t)^{-s/2}$) yields $c_n(K_s^{\mathrm{ch}})$ for $s \neq 0$, and dividing by $s$ and taking $s \to 0^+$ yields $c_n(-\log\sin\theta)$. The same calculation for $\cos\theta = 2^{-1/2}(1+t)^{1/2}$ gives $c_n(\cos\theta)$. Since $\sum_{\ell=1}^\infty \chi_\ell(s)\cos^{2\ell}\theta = K_s^{\mathrm{ch}}(\theta) + \text{const}$ and $\sum_{\ell=1}^\infty |\binom{1/2}{\ell}|\sin^{2\ell}\theta = 1 - \cos\theta$, monotone/dominated convergence gives $\sum_{\ell=n}^\infty \chi_\ell(s) c_n(\cos^{2\ell}\theta) = c_n(K_s^{\mathrm{ch}})$ and $\sum_{\ell=n}^\infty |\binom{1/2}{\ell}||c_n(\sin^{2\ell}\theta)| = |c_n(\cos\theta)|$ for even $n \ge 2$. $\square$

### Consequence (Master Ratio Reduction for Even $n \ge 2$)
Define the exact chordal-to-cut-locus ratio
$$R(\alpha, \beta, n, s) := \frac{c_n(K_s^{\mathrm{ch}})}{\kappa(s)\,|c_n(\cos\theta)|}, \qquad R_0(\alpha, \beta, n, s) := \left(\frac{2}{\pi}\right)^s R(\alpha, \beta, n, s).$$
By Lemmas 2 and 3, for every even $n \ge 2$:
- For all $s \in (-1, D)$: $c_n(K_s) > 0$ whenever $\big(\inf_{\ell \ge n} g_\ell(s)\big) R(\alpha, \beta, n, s) > 1$.
- For all $s \in (0, D)$: with $M(n, s) := \inf_{\ell \ge n} \max(g_\ell(s), h_\ell(s))$,
  $$c_n(K_s) > 0 \quad \text{whenever} \quad \left[\left(\frac{\pi}{2}\right)^s M(n, s)\right] R_0(\alpha, \beta, n, s) > 1.$$

### Lemma 4 (Monotonicity of $g_\ell(s)$ in $\ell$ and $R(\alpha,\beta,n,s)$ in $n$)
1. For every $s \ge -\frac{1}{2}$, the sequence $\ell \mapsto g_\ell(s)$ is **strictly increasing** for all integers $\ell \ge 1$.
2. For all $\alpha \ge 0$, $\beta \ge -\frac{1}{2}$, $s \in (-1, D)$, and $n \ge 1$,
   $$\frac{R(\alpha, \beta, n+1, s)}{R(\alpha, \beta, n, s)} = \frac{(n + \beta + 1)(n + s/2)(n + \alpha + \beta + 5/2)}{(n + \alpha + \beta + 2 - s/2)(n + \alpha + 1)(n - 1/2)}.$$
   In particular, for every $s \in [s_c, D)$, $n \mapsto R(\alpha, \beta, n, s)$ (and hence $n \mapsto R_0(\alpha, \beta, n, s)$) is **strictly increasing** for all $n \ge 1$.

*Proof.*
1. Set $u := \frac{1}{2\ell} \in (0, \frac{1}{2}]$. Then $\log\frac{g_{\ell+1}(s)}{g_\ell(s)} = \frac{s+1}{2}\log\frac{1+u}{1-u} - \log(1+u) - \log(1+su)$.
   - For $s > 0$: $\frac{s+1}{2}\log\frac{1+u}{1-u} > (s+1)u = u + su > \log(1+u) + \log(1+su)$.
   - For $s = 0$: $\frac{1}{2}\log\frac{1+u}{1-u} - \log(1+u) = -\frac{1}{2}\log(1-u^2) > 0$.
   - For $s = -\lambda$ with $\lambda \in (0, \frac{1}{2}]$: using $\log\frac{1+u}{1-u} > 2(u + \frac{u^3}{3})$, $-\log(1+u) \ge -u + \frac{u^2}{2} - \frac{u^3}{3}$, and $-\log(1-\lambda u) > \lambda u + \frac{\lambda^2 u^2}{2} + \frac{\lambda^3 u^3}{3}$, we obtain
     $$\log\frac{g_{\ell+1}(-\lambda)}{g_\ell(-\lambda)} > u^2 \left(\frac{1+\lambda^2}{2} - \frac{\lambda(1-\lambda^2)}{3} u\right) \ge u^2\left(\frac{1}{2} - \frac{1}{12}\right) > 0.$$
2. The step ratio follows directly from Lemma 3(4) (valid identically for $s > 0$, $s = 0$, and $s \in (-1, 0)$). Let $\Delta(n, s)$ denote the numerator minus denominator of this ratio. Writing $s = s_c + \delta$ with $s_c = \alpha - \beta - 1$ and $\delta \ge 0$, direct expansion gives:
   - At $\delta = 0$: the coefficients of $n^2$ and $n^1$ vanish identically, and
     $$\Delta(n, s_c) = \frac{(2\beta + 3)(s_c + 1)(2\beta + s_c + 4)}{4} > 0$$
     (since $2\beta + 3 \ge 2$, $s_c + 1 \ge \frac{1}{2}$, and $2\beta + s_c + 4 \ge \frac{5}{2}$).
   - Moreover, $\frac{\partial \Delta}{\partial s} = n^2 + (\alpha + \beta + 2)n + \frac{1}{4}\big[\alpha(2\beta+1) + (2\beta+1)(\beta+3) + 1\big] > 0$ for all $\alpha \ge 0, \beta \ge -\frac{1}{2}, n \ge 1$.
   Hence $\Delta(n, s) > 0$ for all $s \ge s_c$ and all $n \ge 1$. $\square$

### Lemma 5 (Universal 1-Variable Lower Bound for $s \ge 1/2$)
For every real $s \ge \frac{1}{2}$ and every integer $\ell \ge 2$,
$$\left(\frac{\pi}{2}\right)^s \max\big(g_\ell(s), \, h_\ell(s)\big) > \frac{1}{2}\sqrt{s + 2}.$$

*Proof.* Split into three exhaustive cases:

- **Case 5a: $s \in [\frac{1}{2}, 4]$ and $\ell \ge 2$.** By Lemma 4(1), $g_\ell(s) \ge g_2(s) = \frac{4}{3\sqrt{\pi}}\frac{(3/2)^{(s+1)/2}}{\Gamma(2+s/2)}$. Set $f_2(s) := \log\big((\frac{\pi}{2})^s g_2(s)/\sqrt{s+2}\big)$. Since $\psi'(z) = \sum_{k=0}^\infty (z+k)^{-2} > \int_0^\infty (z+t)^{-2}\,dt = 1/z$,
  $$f_2''(s) = -\frac{1}{4}\psi'\!\left(2 + \frac{s}{2}\right) + \frac{1}{2(s+2)^2} < -\frac{1}{2(s+4)} + \frac{1}{2(s+2)^2} = -\frac{s^2+3s}{2(s+2)^2(s+4)} < 0.$$
  Thus $f_2$ is strictly concave on $[\frac{1}{2}, 4]$, attaining its minimum at an endpoint:
  - At $s = \frac{1}{2}$: using Wendel's upper bound $\Gamma(\frac{9}{4}) = \frac{5}{4}\Gamma(1+\frac{1}{4}) \le \frac{5}{4}\cdot 1^{1/4}\Gamma(1) = \frac{5}{4}$,
    $$\left(\frac{\pi}{2}\right)^{1/2}\frac{g_2(1/2)}{\sqrt{5/2}} = \frac{4 (3/2)^{3/4}}{3\sqrt{5}\,\Gamma(9/4)} \ge \frac{16 (3/2)^{3/4}}{15\sqrt{5}} > \frac{1}{2} \quad \left(\text{since }\left(\frac{16}{15\sqrt{5}}\right)^4\left(\frac{3}{2}\right)^3 = \frac{221184}{1265625} > \frac{1}{16}\right).$$
  - At $s = 4$: $\left(\frac{\pi}{2}\right)^4 \frac{g_2(4)}{\sqrt{6}} = \frac{\pi^{7/2}}{64} > \frac{3^{7/2}}{64} = \frac{27\sqrt{3}}{64} > \frac{1}{2}$.

- **Case 5b: $s > 4$ and $\ell \ge K := \lceil s/2 \rceil \ge 3$** (in fact valid for all $K \ge 2, s \in [2K-2, 2K]$). By Lemma 4(1), $g_\ell(s) \ge g_K(s)$. For $s \in [2K-2, 2K]$, $f_K(s) := \log\big((\frac{\pi}{2})^s g_K(s)/\sqrt{s+2}\big)$ satisfies
  $$f_K''(s) = -\frac{1}{4}\psi'\!\left(K + \frac{s}{2}\right) + \frac{1}{2(s+2)^2} < -\frac{1}{4(2K)} + \frac{1}{2(2K)^2} = -\frac{K-1}{8K^2} < 0,$$
  so $f_K$ is strictly concave on $[2K-2, 2K]$. Define $v_K := (\frac{\pi}{2})^{2K} g_K(2K)$ and $w_K := (\frac{\pi}{2})^{2K-2} g_K(2K-2)$. Directly, $\frac{w_K}{v_K} = (\frac{2}{\pi})^2 \frac{2K-1}{K-1/2} = \frac{8}{\pi^2} < 1$, so for all $s \in [2K-2, 2K]$,
  $$\left(\frac{\pi}{2}\right)^s \frac{g_K(s)}{\sqrt{s+2}} \ge \frac{8}{\pi^2} \frac{v_K}{\sqrt{2K+2}}.$$
  The ratio satisfies, for all $K \ge 2$,
  $$\frac{v_{K+1}/\sqrt{2K+4}}{v_K/\sqrt{2K+2}} = \frac{\pi^2}{16} \frac{2K}{2K+1} \left(1 + \frac{1}{K - \tfrac{1}{2}}\right)^{K+1/2} \sqrt{\frac{2K+2}{2K+4}} > \frac{\pi^2 e}{16}\cdot\frac{4}{5}\cdot\sqrt{\frac{6}{8}} = \frac{\pi^2 e\sqrt{3}}{40} > 1,$$
  using $(K+\frac{1}{2})\log\big(1 + \frac{1}{K-1/2}\big) > (K+\frac{1}{2})\frac{2}{2K} > 1 \implies (1+\frac{1}{K-1/2})^{K+1/2} > e$. Thus $\frac{8}{\pi^2}\frac{v_K}{\sqrt{2K+2}} \ge \frac{8}{\pi^2}\frac{v_2}{\sqrt{6}} = \frac{\pi^{3/2}}{8} > \frac{3\sqrt{3}}{8} > \frac{1}{2}$.

- **Case 5c: $s > 4$ and $2 \le \ell \le M := \lceil s/2 \rceil - 1$.** Here $M \ge 2$ and $2M < s \le 2M + 2$. Set $\tilde{h}_\ell(s) := (\frac{\pi}{2})^s h_\ell(s) = 2\frac{((s+1)/2)_\ell}{(1/2)_\ell}(\frac{4}{\pi^2})^\ell$. Since $\frac{\tilde{h}_{\ell+1}(s)}{\tilde{h}_\ell(s)} = \frac{\ell+(s+1)/2}{\ell+1/2}\frac{4}{\pi^2}$ is strictly decreasing in $\ell$, $\tilde{h}_\ell(s)$ is unimodal in $\ell$, so its minimum on $2 \le \ell \le M$ is attained at $\ell = 2$ or $\ell = M$:
  - At $\ell = 2$: $\frac{\tilde{h}_2(s)}{\sqrt{s+2}} = \frac{32}{3\pi^4}\frac{(s+1)(s+3)}{\sqrt{s+2}} \ge \frac{32 \cdot 35}{3\pi^4\sqrt{6}} > \frac{1120}{3 \cdot 100 \cdot 2.5} > 1.49 > \frac{1}{2}$ (since $(s+1)(s+3)/\sqrt{s+2} = (s+2)^{3/2} - (s+2)^{-1/2}$ is strictly increasing for $s > 0$).
  - At $\ell = M$: since $\frac{s+1}{2} > M + \frac{1}{2}$ and $\tilde{h}_M(s)$ increases with $s$, $\tilde{h}_M(s) > u_M := 2\frac{(M+1/2)_M}{(1/2)_M}(\frac{4}{\pi^2})^M$, while $\sqrt{s+2} \le \sqrt{2M+4}$. For all $M \ge 2$,
    $$\frac{u_{M+1}/\sqrt{2M+6}}{u_M/\sqrt{2M+4}} = \left(4 - \frac{1}{(2M+1)^2}\right)\frac{4}{\pi^2}\sqrt{\frac{2M+4}{2M+6}} \ge \frac{99 \cdot 4}{25\pi^2}\sqrt{\frac{8}{10}} > 1.43 > 1.$$
    Hence $\frac{\tilde{h}_M(s)}{\sqrt{s+2}} > \frac{u_2}{\sqrt{8}} = \frac{1120}{3\pi^4\sqrt{8}} > \frac{1120}{900} > \frac{1}{2}$. $\square$

### Lemma 6 (Universal Gamma Lower Bound for $s_c \ge 1/2$)
For every real pair $(\alpha, \beta)$ with $\beta \ge -\frac{1}{2}$ and $s_c = \alpha - \beta - 1 \ge \frac{1}{2}$, and every $s \in [s_c, D)$:
1. $s \mapsto R_0(\alpha, \beta, 2, s)$ is strictly increasing on $[s_c, D)$.
2. $R_0(\alpha, \beta, 2, s_c)\sqrt{s_c + 2} > \frac{85\pi}{96} > 2$.

*Proof.*
1. Evaluating Lemma 3(4) at $n = 2$ (using $\frac{\Gamma(2+s/2)}{s\Gamma(s/2)} = \frac{s+2}{4}$ and $\Gamma(\frac{3}{2}) = \frac{\sqrt{\pi}}{2}$) gives
   $$R_0(\alpha, \beta, 2, s) = \frac{\pi(s+2)}{2} \cdot \frac{\Gamma(\beta+3)}{\Gamma(\beta+3/2)} \cdot \frac{\Gamma(\alpha+\beta+9/2)}{\Gamma(\alpha+3)} \cdot \frac{\Gamma(\alpha+1-s/2)}{\Gamma(\alpha+\beta+4-s/2)}.$$
   Since $\alpha + 1 - s/2 = (D - s)/2 > 0$ and $\beta + 3 \ge \frac{5}{2} > 0$,
   $$\frac{\partial}{\partial s}\log R_0(\alpha, \beta, 2, s) = \frac{1}{s+2} + \frac{1}{2}\Big(\psi(\alpha+\beta+4-s/2) - \psi(\alpha+1-s/2)\Big) > 0.$$
2. Change variables to $x := s_c + 2 = \alpha - \beta + 1 \ge \frac{5}{2}$ and $y := \beta + \frac{3}{2} \ge 1$ (so $\alpha = x + y - \frac{5}{2}$, $\beta = y - \frac{3}{2}$), and set
   $$F(x, y) := R_0(\alpha, \beta, 2, s_c)\sqrt{s_c+2} = \frac{\pi}{2} x^{3/2} \frac{\Gamma(y+3/2)}{\Gamma(y)} \frac{\Gamma(x+2y+1/2)}{\Gamma(x+y+1/2)} \frac{\Gamma(x/2+y-1/2)}{\Gamma(x/2+2y+1)}.$$
   Using $\frac{1}{x} = \int_0^\infty e^{-xt}\,dt$ and $\psi(z) - \psi(w) = \int_0^\infty \frac{e^{-wt} - e^{-zt}}{1 - e^{-t}}\,dt$ (with $t \mapsto 2t$ in the last bracket),
   $$\frac{\partial \log F}{\partial x} = \int_0^\infty e^{-xt} \Phi_x(y, e^{-t})\,dt,$$
   where, for $q = e^{-t} \in (0, 1)$ and $u := q^y \in (0, q]$,
   $$(1-q^2)\Phi_x(y, q) = \frac{3}{2}(1-q^2) + (1+q)\sqrt{q}\,u(1-u) - \frac{u^2}{q}(1 - q^3 u^2)$$
   $$= \left[\frac{3}{2}(1-q^2) - \frac{u^2}{q}(1-q^3)\right] + \Big[(u\sqrt{q} - u^2 q^2) + (u q^{3/2} - u^3 q^2)\Big](1 - u).$$
   Since $0 < u \le q < 1$, we have $u^2 q^2 \le u q^3 < u\sqrt{q}$ and $u^3 q^2 \le u q^4 < u q^{3/2}$, so the second bracket is strictly positive; and the first bracket is at least $\frac{3}{2}(1-q^2) - q(1-q^3) = \frac{1}{2}(1-q)^2(2q^2+4q+3) > 0$. Therefore $\frac{\partial \log F}{\partial x} > 0$, so $F(x, y) \ge F(\frac{5}{2}, y)$ for all $x \ge \frac{5}{2}$.

   At $x = \frac{5}{2}$, apply Wendel's two-sided inequality $\frac{w}{(w+\theta)^{1-\theta}} \le \frac{\Gamma(w+\theta)}{\Gamma(w)} \le w^\theta$ ($w > 0, \theta \in (0, 1)$, immediate from Hölder's inequality) to the three Gamma ratios:
   $$\frac{\Gamma(y+3/2)}{\Gamma(y)} \ge \frac{y(y+1)}{(y+3/2)^{1/2}}, \qquad \frac{\Gamma(2y+3)}{\Gamma(2y+9/4)} \ge \frac{2y+9/4}{(2y+3)^{1/4}}, \qquad \frac{\Gamma(y+3)}{\Gamma(y+3/4)} \le (y+2)(y+1)(y+3/4)^{1/4}.$$
   Cancelling $(y+1)$ gives
   $$F\!\left(\frac{5}{2}, y\right) \ge \mathrm{LB}(y) := \frac{\pi}{2}\left(\frac{5}{2}\right)^{3/2} \frac{y(2y+9/4)}{(y+2)(y+3/2)^{1/2}(2y+3)^{1/4}(y+3/4)^{1/4}}.$$
   Differentiating $\log \mathrm{LB}(y)$ yields the exact identity
   $$\frac{d}{dy}\log \mathrm{LB}(y) = \frac{3}{4}\!\left(\frac{1}{y} - \frac{1}{y+2}\right) + \frac{1}{4}\!\left(\frac{1}{y} - \frac{1}{y+3/4}\right) + \frac{3}{4}\!\left(\frac{1}{y+9/8} - \frac{1}{y+3/2}\right) + \frac{1}{4}\!\left(\frac{1}{y+9/8} - \frac{1}{y+2}\right) > 0$$
   for all $y > 0$. Hence for all $y \ge 1$,
   $$F(x, y) \ge \mathrm{LB}(1) = \frac{85\pi}{48\,(35/4)^{1/4}} > \frac{85\pi}{48 \cdot 2} = \frac{85\pi}{96} > \frac{255}{96} > 2. \qquad \square$$

### Completion of Sufficiency (Part 2 of the Main Theorem)
By Lemma 2(3), $c_n(K_s) > 0$ for all odd $n \ge 1$. Now let $n \ge 2$ be even and $s \in [s_c, D)$:
- **All spaces with $s_c \ge \frac{1}{2}$** (all $\mathbb{R}\mathrm{P}^d$ $d \ge 4$, all $\mathbb{C}\mathrm{P}^d$ $d \ge 3$, all $\mathbb{H}\mathrm{P}^d$ $d \ge 2$, $\mathbb{O}\mathrm{P}^2$, and all real pairs with $\beta \ge -\frac{1}{2}, s_c \ge \frac{1}{2}$): combining Lemmas 4(2), 5, and 6,
  $$\left[\left(\frac{\pi}{2}\right)^s M(n, s)\right] R_0(\alpha, \beta, n, s) \ge \left[\left(\frac{\pi}{2}\right)^s M(2, s)\right] R_0(\alpha, \beta, 2, s) > \frac{1}{2}\sqrt{s+2}\cdot R_0(\alpha, \beta, 2, s_c) \ge \frac{1}{2} F(s_c+2, \beta+\tfrac{3}{2}) > 1.$$
  Hence $c_n(K_s) > 0$.
- **The three spaces with $s_c \le 0$** ($\mathbb{R}\mathrm{P}^2$ with $D=2, s_c=-\frac{1}{2}$; $\mathbb{R}\mathrm{P}^3$ with $D=3, s_c=0$; $\mathbb{C}\mathrm{P}^2$ with $D=4, s_c=0$): here $s \in [s_c, D) \subset [-\frac{1}{2}, 4)$. By Lemma 4, $g_\ell(s) \ge g_2(s)$ for all $\ell \ge n \ge 2$ and $R(\alpha,\beta,n,s) \ge R(\alpha,\beta,2,s)$. Using $|s||\Gamma(s/2)| = 2\Gamma(1+s/2)$ (which holds continuously across $s = 0$ on $(-2, \infty)$) and $\Gamma(2+s/2)$ cancellation,
  $$g_2(s) R(\alpha, \beta, 2, s) = \frac{8}{3\sqrt{\pi}} \left(\frac{3}{2}\right)^{(s+1)/2}\left(\frac{\pi}{2}\right)^{s+1} \frac{\Gamma(\alpha+1-s/2)\Gamma(\beta+3)\Gamma(\alpha+\beta+9/2)}{\Gamma(1+s/2)\Gamma(\alpha+\beta+4-s/2)\Gamma(\beta+3/2)\Gamma(\alpha+3)}.$$
  For $s \in [-\frac{1}{2}, 4)$, $1 + s/2 < 3$, so $\psi(1+s/2) < \psi(3) = \frac{3}{2} - \gamma < 1 < \log\frac{3\pi^2}{8}$ (as $3\pi^2/8 > 3.67 > e$). Hence
  $$\frac{\partial}{\partial s}\log\big(g_2(s)R(\alpha,\beta,2,s)\big) = \frac{1}{2}\left[\log\frac{3\pi^2}{8} - \psi\!\left(1+\frac{s}{2}\right) + \psi(\alpha+\beta+4-s/2) - \psi(\alpha+1-s/2)\right] > 0.$$
  Thus $g_2(s) R(\alpha,\beta,2,s) \ge g_2(s_c) R(\alpha,\beta,2,s_c)$, whose exact values are:
  - $\mathbb{R}\mathrm{P}^3$ ($s_c = 0$): $\frac{7\sqrt{6}\,\pi^{3/2}}{48} \approx 1.9891 > 1$;
  - $\mathbb{C}\mathrm{P}^2$ ($s_c = 0$): $\frac{35\sqrt{6\pi}}{64} \approx 2.3743 > 1$;
  - $\mathbb{R}\mathrm{P}^2$ ($s_c = -\frac{1}{2}$): $\frac{16\cdot 6^{1/4}\sqrt{\pi}\,\Gamma(1/4)}{77\,\Gamma(3/4)^2} \approx 1.3917 > 1$ (elementarily, $\Gamma(\frac{3}{4}) = \frac{4}{3}\Gamma(1+\frac{3}{4}) \le \frac{4}{3}$ and $\Gamma(\frac{1}{4})\Gamma(\frac{3}{4}) = \pi\sqrt{2}$ give $\ge \frac{27\cdot 24^{1/4}\pi^{3/2}}{308} > \frac{27 \cdot 2.2 \cdot 5.5}{308} > 1.06 > 1$).

  Hence $c_n(K_s) > 0$ for every $n \ge 1$ and every $s \in [s_c, D)$ without even invoking the Bilyk–Grabner interval theorem. $\square$

### Lemma 7 (Elementary Necessity for ALL $s \in (-2, s_c)$ — Part 3 of the Main Theorem)
Fix $\alpha \ge 0$, $\beta \ge -\frac{1}{2}$, and $s \in (-1, s_c)$. Then:
- **(a) Cut-locus lower bound:** For all $\ell \ge n \ge \max\!\big(2, \frac{2(s+1)(s+2)}{\pi^2}+1\big)$,
  $$B_\ell(s) \ge \left(1 - \frac{1}{2\ell}\right)\left(1 - \frac{(s+1)(s+2)}{\pi^2(\ell - 1/2)}\right) \kappa(s)\left|\binom{1/2}{\ell}\right| \ge \frac{1}{4}\kappa(s)\left|\binom{1/2}{\ell}\right|.$$
- **(b) Diagonal upper bound:** There exists an explicit constant $K(s) > 0$ such that for all $\ell \ge 1$, $A_\ell(s) \le K(s)\,\chi_\ell(s)$.
- **(c) Negativity for large even $n$:** $c_n(K_s) < 0$ for all sufficiently large even $n$. Consequently, for every $s \in (-2, s_c)$, $K_s$ is not conditionally positive definite and $\sigma$ is not a minimizer of $I_s$.

*Proof.*
**(a)** From Lemma 3(1), $|\Gamma(\ell+ir/2)|^2 \ge \Gamma(\ell)^2 e^{-r^2/(4(\ell-1/2))} \ge \Gamma(\ell)^2\big(1 - \frac{r^2}{4(\ell-1/2)}\big)$. Integrating against $r^s e^{-\pi r/2}$ ($s > -1$) yields
$$\int_0^\infty r^s e^{-\pi r/2}|\Gamma(\ell+ir/2)|^2\,dr \ge \Gamma(\ell)^2 \Gamma(s+1)\left(\frac{2}{\pi}\right)^{s+1}\left(1 - \frac{(s+1)(s+2)}{\pi^2(\ell-1/2)}\right).$$
By log-convexity of $\Gamma$, $\Gamma(\ell+\frac{1}{2})^2 \le \Gamma(\ell)\Gamma(\ell+1) = \ell\Gamma(\ell)^2$, so $\frac{\Gamma(\ell)^2(\ell-1/2)}{\Gamma(\ell+1/2)^2} \ge 1 - \frac{1}{2\ell}$. Dividing by $2\pi(1/2)_\ell\ell!\gamma(s)$ gives (a), and summing over $\ell \ge n$ gives $\sum_{\ell=n}^\infty B_\ell(s)|c_n(\sin^{2\ell}\theta)| \ge \frac{1}{4}\kappa(s)|c_n(\cos\theta)|$.

**(b)** For any $\ell \ge 1$ and $y = r/2 > 0$, since $x \mapsto \log(1 + y^2/x^2)$ is strictly decreasing,
$$\log\frac{\Gamma(\ell)^2}{|\Gamma(\ell+iy)|^2} = \sum_{k=0}^\infty \log\!\left(1 + \frac{y^2}{(\ell+k)^2}\right) > \int_\ell^\infty \log\!\left(1 + \frac{y^2}{x^2}\right) dx = \ell\,\phi\!\left(\frac{y}{\ell}\right),$$
where $\phi(u) := 2u\arctan u - \log(1+u^2)$. Since $\phi'(u) = 2\arctan u$:
- On $u \in [0, 1]$: concavity of $\arctan$ gives $\arctan u \ge \frac{\pi}{4} u$, so $\phi(u) \ge \frac{\pi}{4}u^2 \ge \frac{1}{2}u^2$.
- On $u \ge 1$: $\phi'(u) \ge \frac{\pi}{2}$ and $\phi(1) = \frac{\pi}{2} - \log 2$, so $\phi(u) \ge \frac{\pi}{2}u - \log 2$. Hence for $y \ge \ell$,
  $$e^{-\ell\phi(y/\ell)} \le e^{\ell\log 2 - \frac{\pi}{2} y} = e^{\ell\log 2 - \frac{\pi-1}{2} y} e^{-y/2} \le e^{-(\frac{\pi-1}{2} - \log 2)\ell} e^{-y/2} < e^{-y/2}$$
  (since $\frac{\pi-1}{2} > 1.07 > 0.7 > \log 2$).
Therefore, for all $\ell \ge 1$ and $s > -1$ (so $\ell^{(s+1)/2} \ge 1$),
$$\int_0^\infty r^s |\Gamma(\ell+ir/2)|^2\,dr \le 2^{s+1}\Gamma(\ell)^2 \left[\int_0^\infty y^s e^{-y^2/(2\ell)}\,dy + \int_0^\infty y^s e^{-y/2}\,dy\right] \le C_0(s)\,\Gamma(\ell)^2\,\ell^{(s+1)/2},$$
with $C_0(s) = 2^{s+1}[2^{(s-1)/2}\Gamma(\frac{s+1}{2}) + 2^{s+1}\Gamma(s+1)]$. Dividing by $2\pi(1/2)_\ell\ell!\gamma(s)$ and noting that $\frac{\Gamma(\ell)^2 \ell^{(s+1)/2}}{\Gamma(\ell+1/2)\Gamma(\ell+s/2)} = (\frac{\ell}{\ell-1/2})^{(s+1)/2} g_\ell(s)$ is uniformly bounded in $\ell \ge 1$ (since $\lim_{\ell\to\infty} g_\ell(s) = 1$, and $g_\ell(s) > 0$ is finite for each $\ell \ge 1$), we obtain $A_\ell(s) \le K(s)\chi_\ell(s)$ for an explicit constant $K(s) > 0$, hence $\sum_{\ell=n}^\infty A_\ell(s)c_n(\cos^{2\ell}\theta) \le K(s) c_n(K_s^{\mathrm{ch}})$.

**(c)** Combining (a) and (b) in Lemma 2, for every even $n \ge n_0(s)$,
$$c_n(K_s) \le \frac{1}{4}\kappa(s)|c_n(\cos\theta)| \Big(4 K(s) R(\alpha, \beta, n, s) - 1\Big).$$
By Lemma 4(2), with $\delta := s_c - s > 0$,
$$\frac{R(\alpha, \beta, n+1, s)}{R(\alpha, \beta, n, s)} = 1 - \frac{\delta}{n} + O\!\left(\frac{1}{n^2}\right) \le 1 - \frac{\delta}{2n} \le e^{-\delta/(2n)}$$
for all $n \ge n_1(\alpha, \beta, s)$. Telescoping yields $R(\alpha, \beta, n, s) \le R(\alpha, \beta, n_1, s)\exp(-\frac{\delta}{2}\sum_{k=n_1}^{n-1}\frac{1}{k}) \to 0$ as $n \to \infty$. Thus $4 K(s) R(\alpha, \beta, n, s) < 1$ and $c_n(K_s) < 0$ for all sufficiently large even $n$.

Finally, if $s_0 \in (-2, -1]$ and $K_{s_0}$ were conditionally positive definite on $\mathbb{F}\mathrm{P}^d$, then since $s_0 < 0$ and $s_c \ge -\frac{1}{2} > -1$, Bilyk–Grabner's interval theorem (`arXiv:2410.22104` Theorem `thm:posdefinterval`, valid on any compact metric space for $s_0 < 0$) would imply that $K_{s'}$ is conditionally positive definite for every $s' \in (s_0, D)$, in particular for $s' \in (-1, s_c)$, contradicting the above. $\square$

---

## 4. Direct Certified `arb` Verification Table

Although the proof in §3 requires zero computer assistance, [verify.py](verify.py) independently evaluates the exact Jacobi–Fourier coefficients $c_n(K_s)$ in certified `python-flint` (`arb`) ball arithmetic (including exact Hadamard-regularized moments for integer $s \in \{0, 1, 2, 3\}$):
- **At exact $s = s_c$ ($1 \le n \le 60$):** Certified $c_n(K_{s_c}) > 0$ for every $1 \le n \le 60$ on all 12 spaces $\mathbb{R}\mathrm{P}^2, \dots, \mathbb{R}\mathrm{P}^7$, $\mathbb{C}\mathrm{P}^2, \mathbb{C}\mathrm{P}^3, \mathbb{C}\mathrm{P}^4$, $\mathbb{H}\mathrm{P}^2, \mathbb{H}\mathrm{P}^3$, $\mathbb{O}\mathrm{P}^2$.
- **Below $s_c$ (necessity & refutation certificates):** Certified $c_n(K_s) < 0$ at explicit even $n$ (with all odd $n$ certified positive):
  - $\mathbb{R}\mathrm{P}^2$ ($s_c = -\frac{1}{2}$): $s = -\frac{29}{50} = -0.58$ fails at $n = 162$ ($N = 324$), refuting BMN/BG's numerical suggestion $s_3(\mathbb{R}) \le -0.59$.
  - $\mathbb{R}\mathrm{P}^3$ ($s_c = 0$): $s = -\frac{1}{5} = -0.2$ fails at $n = 60$ ($N = 120$), refuting BMN/BG's numerical suggestion $s_4(\mathbb{R}) \le -0.125$.
  - Table 1 exact $s = 0$: certified negative coefficients for $\mathbb{R}\mathrm{P}^4$ ($n=8$), $\mathbb{C}\mathrm{P}^3$ ($n=6$), $\mathbb{H}\mathrm{P}^2$ ($n=10$), $\mathbb{O}\mathrm{P}^2$ ($n=8$).
  - Positive $s < s_c$: $\mathbb{R}\mathrm{P}^4$ at $s = 0.1$ ($n=14$), $\mathbb{C}\mathrm{P}^3$ at $s = 0.2$ ($n=10$), $\mathbb{H}\mathrm{P}^2$ at $s = 0.2$ ($n=22$), $\mathbb{O}\mathrm{P}^2$ at $s = 1.5$ ($n=66$).

---

## 6. Lean 4 Formalization Blueprint (not run locally on `fishtank`)

Because the proof in §3 is completely elementary and requires zero finite-dimension casework or ball arithmetic, it is unusually clean to formalize in Lean 4 / Mathlib:
1. **`MasterExpansion` (Lemmas 1–2):** Power series of $\cosh(r\arcsin u)$ via `HasDerivAt` and uniqueness of analytic ODE solutions; Rodrigues' formula for Jacobi polynomials $P_n^{(\alpha,\beta)}$ and Beta integral evaluation (`Complex.Gamma` / `Real.Gamma` / `MeasureTheory.integral_rpow`); Fubini–Tonelli (`MeasureTheory.lintegral_tsum`, `MeasureTheory.integral_integral_swap`).
2. **`GammaBounds` (Lemma 3):** Product formula for $|\Gamma(\ell + iy)|^2$ via `Complex.Gamma_mul_Gamma_one_sub` and `Complex.Gamma_add_one`; $\psi'(\ell) \le (\ell-1/2)^{-1}$; Wendel's inequality (`ConvexOn.rpow` / `ENNReal.lintegral_mul_le_Lp_mul_Lq` Hölder inequality on $\Gamma$).
3. **`Monotonicity` (Lemmas 4–6):** Purely algebraic polynomial identities (`ring` / `nlinarith` / `positivity`) for $\Delta(n, s) > 0$, $(1-q^2)\Phi_x(y, q) > 0$, and $\frac{d}{dy}\log\mathrm{LB}(y) > 0$; concavity of $f_2, f_K$ via $\psi'(z) > 1/z$; elementary numerical bounds via `norm_num` + `Real.pi_gt_d2` / `Real.exp_one_lt_d9`.
4. **`Necessity` (Lemma 7):** $\phi(u) = 2u\arctan u - \log(1+u^2)$ bounds via `Real.arctan_le` / convexity; telescoping product $\prod (1 - \delta/(2k)) \to 0$.
5. **Bridge to `I_s` minimization:** Bilyk–Grabner `thm:posdef` / `thm:energyminimize` (characterizing minimality of $\sigma$ by $c_n(K_s) \ge 0$ for all $n \ge 1$) is standard potential theory on two-point homogeneous spaces and can either be axiomatized as the classical harmonic-analysis bridge or proved via the addition theorem for Jacobi polynomials.

---

## 7. Honest Calibration: 8.0/10 (`10 = GRH`)

**Why 8.0/10:**
- **Completely solves a genuine, named open problem in published harmonic analysis / potential theory** that the authors (Bilyk & Grabner, Springer ANHA 2025 / `arXiv:2410.22104`) explicitly described as *"absolutely mysterious"*, cutting the best known bounds (BMN 2024) in half to the **exact** threshold $s_c(\mathbb{F}\mathrm{P}^d) = \frac{D-m}{2}-1$ across **all** projective spaces $\mathbb{F}\mathrm{P}^d$ of **all** dimensions $d \ge 2$ ($\mathbb{R}, \mathbb{C}, \mathbb{H}, \mathbb{O}$), proving **both** sufficiency (with strict positivity and uniqueness, closed at $s_c$) and necessity, settling both open entries of Bilyk–Grabner Table 1 ($\mathbb{R}\mathrm{P}^3$ and $\mathbb{C}\mathrm{P}^2$), refuting published numerical thresholds for $\mathbb{R}\mathrm{P}^2$ and $\mathbb{R}\mathrm{P}^3$, and answering Grabner's Question 5.1 (`ARXM-30002`) affirmatively for the canonical geodesic distance on every projective space.
- **Zero dimension cap, zero computer assistance:** Unlike a finite-dimension ball-arithmetic check, the proof is a single unified, self-contained, 3-page purely analytic argument (a new exact trigonometric–Laplace decomposition $e^{-r\theta} = c_0(r) + \sum c_\ell(r)(\cos^{2\ell}\theta - e^{-\pi r/2}\sin^{2\ell}\theta)$ separating diagonal and cut-locus contributions, which simultaneously yields unconditional odd-degree positivity, exact sufficiency, and exact necessity, and even extends to all real Jacobi pairs $(\alpha, \beta)$ with $\beta \ge -\frac{1}{2}, \alpha - \beta \ge \frac{3}{2}$).

**Why not 8.5–9.0/10:**
- It does not determine the exact minimizers in the non-uniform regime $s \in (-2, s_c)$ (where BMN 2024 observed multiple phase transitions between discrete/submanifold measures and $\sigma$), nor does it extend to higher-rank symmetric spaces (such as Grassmannians $\mathrm{Gr}(k, n)$) or general compact manifolds without two-point homogeneity.
- The proof uses classical special-function machinery (Jacobi polynomials, Gamma/digamma inequalities, Laplace transforms) rather than introducing a deep new structural theory.

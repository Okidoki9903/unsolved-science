# Unconditional Refutation of Problem 4.1 (`ARXM-30197`, López 2025)

## 1. Target Identification & Verbatim Problem Statement

- **UnsolvedScience ID:** `ARXM-30197` *(catalog entry for López 2025; this submission specifically resolves Section 4, Problem 4.1)*
- **Primary Source:** Rafael López, *Open problems on compact constant mean curvature surfaces with boundary*, `arXiv:2505.01143v1` (May 2025; Contemporary Mathematics / AMS CONM volume), Section 4 (*The Dirichlet problem for the cmc equation*), **Problem 4.1** (`\label{p41}`, rated **`[4*]`** out of `5*` by the author).
- **Domain:** Differential Geometry / Geometric Analysis / Nonlinear Elliptic PDE (`math.DG`).
- **Resolution:** Unconditional negative resolution (simultaneous counterexample to all three parts (1), (2), and (3) of Problem 4.1).

### Verbatim Statement from Primary Source (`open-problems-cmc-finalversion.tex`, lines 394–416)

Consider the Dirichlet problem for the constant mean curvature (CMC) graph equation on a bounded planar domain $\Omega \subset \mathbb{R}^2$ with constant mean curvature $H \in \mathbb{R}$ and continuous boundary data $\varphi : \partial\Omega \to \mathbb{R}$:
$$\left\{\begin{aligned}
\mathrm{div}\frac{Du}{\sqrt{1+|Du|^2}} &= 2H, && \text{in } \Omega, \\
u &= \varphi, && \text{on } \partial\Omega,
\end{aligned}\right. \tag{4.1}$$
where $u \in C^2(\Omega) \cap C^0(\overline{\Omega})$. Writing $|\Omega|$ for the area of $\Omega$, $L = L(\partial\Omega)$ for the length of $\partial\Omega$, and $\mathrm{diam}(\Omega)$ for the diameter of $\Omega$, López notes that prior existence theorems for $\varphi = 0$ (e.g., López–Montiel 1995–1996, López 2002, López 2019) give existence under $2|\Omega|H^2 < \pi$, $LH^2 < \sqrt{3}\pi$ (as printed in `arXiv:2505.01143v1`), $\mathrm{diam}(\Omega) < 1/|H|$, or curvature/strip conditions such as $\kappa > |H|$, whereas spherical caps over round disks attain the thresholds $|\Omega|H^2 < \pi$, $L|H| < 2\pi$, and $\mathrm{diam}(\Omega) < 2/|H|$. He then poses:

> **Problem 4.1 (`[4*]`, `\label{p41}`).** *Let $\Omega$ be a bounded convex domain. Solve the Dirichlet problem (4.1) for $\varphi = 0$ under each one of the following hypothesis:*
> 1. *$|\Omega| H^2 < \pi$.*
> 2. *$L H^2 < 2\pi$.*
> 3. *$\mathrm{diam}(\Omega) < 2/|H|$.*

*(Dimensional note on Part 2: Under dilation $\Omega \mapsto \lambda\Omega$, $H \mapsto \lambda^{-1} H$, the dimensionless scale-invariant perimeter quantity is $L|H|$; for a disk of radius $R < 1/|H|$ one has $L|H| < 2\pi$, while for $H = 1$ the literal inequality $L H^2 < 2\pi$ and the scale-invariant inequality $L|H| < 2\pi$ coincide identically. Our counterexample family at $H = 1$ satisfies both $L H^2 < 2\pi$ and $L|H| < 2\pi$, and by homothety $\Omega \mapsto |H|^{-1}\Omega$ refutes the scale-invariant versions of (1), (2), and (3) for every nonzero $H \in \mathbb{R} \setminus \{0\}$, as well as the literal (2) for every $0 < |H| \le 1$.)*

---

## 2. Main Theorem

**Theorem 1 (Simultaneous Refutation of Problem 4.1(1)–(3)).**
*Fix any odd integer $k \ge 3$ and any real constant*
$$0 < c < c_{\max}(k) := \frac{(k^2 - 1)(k^2 - 3)}{4k^2}.$$
*For $\varepsilon > 0$ with $c\varepsilon^2 + (k^2 - 1)\varepsilon < 1$, let $\Omega_{k,c,\varepsilon} \subset \mathbb{R}^2$ be the smooth, real-analytic, strictly convex bounded planar domain of constant width whose support function is*
$$h_\varepsilon(\theta) := 1 - c\varepsilon^2 + \varepsilon \cos(k\theta), \qquad \theta \in \mathbb{R} / 2\pi\mathbb{Z}.$$
*Then:*
1. *For every $\varepsilon \in (0, 1/k^2)$, $\Omega_{k,c,\varepsilon}$ is real-analytic and strictly convex, and for $H = 1$ it simultaneously satisfies all three hypotheses of Problem 4.1:*
   $$\mathrm{diam}(\Omega_{k,c,\varepsilon}) = 2(1 - c\varepsilon^2) < 2, \qquad L(\partial\Omega_{k,c,\varepsilon}) = 2\pi(1 - c\varepsilon^2) < 2\pi, \qquad |\Omega_{k,c,\varepsilon}| = \pi\!\left((1 - c\varepsilon^2)^2 - \frac{k^2 - 1}{2}\varepsilon^2\right) < \pi.$$
2. *There exists $\varepsilon_0 = \varepsilon_0(k, c) > 0$ such that for all $\varepsilon \in (0, \varepsilon_0)$, the Dirichlet problem*
   $$\mathrm{div}\frac{Du}{\sqrt{1+|Du|^2}} = 2 \quad \text{in } \Omega_{k,c,\varepsilon}, \qquad u = 0 \quad \text{on } \partial\Omega_{k,c,\varepsilon}$$
   *admits **no** classical solution $u \in C^2(\Omega_{k,c,\varepsilon}) \cap C^0(\overline{\Omega_{k,c,\varepsilon}})$.*

*In particular, taking the canonical rational witness $k = 3$ and $c = \frac{1}{2} < \frac{4}{3} = c_{\max}(3)$ (for which the scaled boundary overhang slope converges to the exact rational constant $+\frac{1}{3} > 0$), all three parts (1), (2), and (3) of Problem 4.1 fail simultaneously—even for real-analytic, strictly convex domains of constant width arbitrarily close in $C^\infty$ to the unit disk. By homothety $\Omega \mapsto |H|^{-1}\Omega$ (and $u \mapsto -u$ when $H < 0$), the same non-existence holds for every $H \neq 0$ under the scale-invariant hypotheses $|\Omega|H^2 < \pi$, $L|H| < 2\pi$, and $\mathrm{diam}(\Omega) < 2/|H|$.*

**Remark 1 (Geometric mechanism and formal/numerical heuristic above $c_{\max}(k)$).**
Notice that $|\Omega_{k,c,\varepsilon}| < \pi$ automatically implies the Giusti–Cheeger condition $2|H| < h(\Omega_{k,c,\varepsilon}) = \inf_{E \subseteq \Omega_{k,c,\varepsilon}} P(E)/|E|$ by the planar isoperimetric inequality ($P(E)/|E| \ge \sqrt{4\pi/|E|} \ge \sqrt{4\pi/|\Omega|} > 2$). Hence a generalized BV minimizer $u^* \in C^\infty(\Omega_{k,c,\varepsilon}) \cap BV(\Omega_{k,c,\varepsilon})$ of the capillary-type energy $\mathcal{J}$ always exists (Giusti 1978), even though Theorem 1 proves no classical solution with $u = 0$ on $\partial\Omega_{k,c,\varepsilon}$ exists for $0 < c < c_{\max}(k)$ and small $\varepsilon > 0$. Formally and numerically (`verify.py` at $k = 3$, $c = 2 > \frac{4}{3}$), the perturbative small-branch CMC disk transitions from boundary overhang ($\partial_t\eta > 0$ near $\phi = (2j+1)\pi/k$) for $c < c_{\max}(k)$ to negative slope ($\partial_t\eta < 0$) for $c > c_{\max}(k)$; Theorem 1 rigorously establishes the non-existence side $0 < c < c_{\max}(k)$, while graphical existence for $c > c_{\max}(k)$ and boundary-detachment geometry of $u^*$ are noted only as formal/numerical observations.

**Remark 2 (Even harmonics and ellipses).**
For even $k \ge 2$, the polar perturbation $r_\varepsilon(\phi) = 1 - c\varepsilon^2 + \varepsilon\cos(k\phi)$ has $|\Omega_\varepsilon| < \pi \iff c > \frac{1}{4}$, $L(\partial\Omega_\varepsilon) < 2\pi \iff c > \frac{k^2}{4}$, and non-existence of CMC graphs for $c < c_*(k) = \frac{2k^4 - 4k^2 + 3}{4k^2}$. For $k = 2$, $c_*(2) = \frac{19}{16} > 1 > \frac{1}{4}$, so even small smooth perturbations of the disk in the ellipse mode refute Parts (1) and (2), while odd-harmonic constant-width domains ($k \ge 3$ odd) are essential to simultaneously break the diameter bound $\mathrm{diam}(\Omega) < 2$ in Part (3).

---

## 3. Complete Self-Contained Proof of Theorem 1

Fix an odd integer $k \ge 3$ and $c \in (0, c_{\max}(k))$. We abbreviate $\Omega_\varepsilon := \Omega_{k,c,\varepsilon}$. Note that since $H = 1 > 0$, any classical solution $u \in C^2(\Omega_\varepsilon) \cap C^0(\overline{\Omega_\varepsilon})$ of (4.1) with $\varphi = 0$ is real-analytic in $\Omega_\varepsilon$ by interior elliptic regularity for the mean curvature equation and satisfies $u < 0$ in $\Omega_\varepsilon$ by the strong maximum principle.

### Step 1: Exact Geometry and Polar Boundary Expansion of $\Omega_\varepsilon$

The planar curve $\partial\Omega_\varepsilon$ with support function $h_\varepsilon(\theta) = 1 - c\varepsilon^2 + \varepsilon\cos(k\theta)$ is parametrized in complex form $z_\varepsilon(\theta) = x_\varepsilon(\theta) + i y_\varepsilon(\theta)$ by
$$z_\varepsilon(\theta) = e^{i\theta}\big(h_\varepsilon(\theta) + i h_\varepsilon'(\theta)\big) = e^{i\theta}\big(1 - c\varepsilon^2 + \varepsilon\cos(k\theta) - i k\varepsilon\sin(k\theta)\big).$$
Its tangent derivative is $z_\varepsilon'(\theta) = i e^{i\theta}\rho_\varepsilon(\theta)$, where the radius of curvature is
$$\rho_\varepsilon(\theta) := h_\varepsilon(\theta) + h_\varepsilon''(\theta) = 1 - c\varepsilon^2 - (k^2 - 1)\varepsilon\cos(k\theta).$$

**Lemma 1 (Strict convexity, exact invariants, and polar representation).**
*For all sufficiently small $\varepsilon > 0$ (specifically $c\varepsilon^2 + (k^2 - 1)\varepsilon < 1$):*
1. *$\rho_\varepsilon(\theta) > 0$ for all $\theta \in S^1$, so $\partial\Omega_\varepsilon$ is a real-analytic, strictly convex simple closed curve enclosing $\Omega_\varepsilon$ with $0 \in \Omega_\varepsilon$.*
2. *Since $k$ is odd, $h_\varepsilon(\theta) + h_\varepsilon(\theta + \pi) = 2(1 - c\varepsilon^2)$ identically; hence $\Omega_\varepsilon$ has constant width $2(1 - c\varepsilon^2)$ and*
   $$\mathrm{diam}(\Omega_\varepsilon) = 2(1 - c\varepsilon^2) < 2.$$
3. *The exact perimeter and area of $\Omega_\varepsilon$ are*
   $$L(\partial\Omega_\varepsilon) = \int_0^{2\pi} \rho_\varepsilon(\theta)\,d\theta = 2\pi(1 - c\varepsilon^2) < 2\pi,$$
   $$|\Omega_\varepsilon| = \frac{1}{2}\int_0^{2\pi}\big(h_\varepsilon(\theta)^2 - h_\varepsilon'(\theta)^2\big)\,d\theta = \pi\!\left((1 - c\varepsilon^2)^2 - \frac{k^2 - 1}{2}\varepsilon^2\right) < \pi.$$
   *In particular,*
   $$L(\partial\Omega_\varepsilon) - 2|\Omega_\varepsilon| = 2\pi\!\left(c + \frac{k^2 - 1}{2}\right)\varepsilon^2 - 2\pi c^2 \varepsilon^4.$$
4. *In polar coordinates $(r, \phi)$ around the origin, $\partial\Omega_\varepsilon$ is the graph $r = r_\varepsilon(\phi)$ of a smooth positive function $r_\varepsilon \in C^\infty(S^1)$ satisfying*
   $$\|r_\varepsilon(\phi) - 1 - \varepsilon\cos(k\phi)\|_{C^3(S^1)} = O(\varepsilon^2) \qquad (\varepsilon \to 0^+).$$

*Proof.*
(1)–(3) follow directly from the elementary identities for support functions of planar convex bodies: $|z_\varepsilon'(\theta)| = \rho_\varepsilon(\theta) > 0$ yields $L = \int_0^{2\pi} (h_\varepsilon + h_\varepsilon'')\,d\theta = \int_0^{2\pi} h_\varepsilon\,d\theta = 2\pi(1 - c\varepsilon^2)$, while Green's theorem gives
$$|\Omega_\varepsilon| = \frac{1}{2}\int_0^{2\pi} \mathrm{Im}\big(\overline{z_\varepsilon(\theta)} z_\varepsilon'(\theta)\big)\,d\theta = \frac{1}{2}\int_0^{2\pi} h_\varepsilon(\theta)\big(h_\varepsilon(\theta) + h_\varepsilon''(\theta)\big)\,d\theta = \frac{1}{2}\int_0^{2\pi}\big(h_\varepsilon^2 - h_\varepsilon'^2\big)\,d\theta,$$
which evaluates via $\int_0^{2\pi}\cos^2(k\theta)\,d\theta = \int_0^{2\pi}\sin^2(k\theta)\,d\theta = \pi$ to $\pi\big((1-c\varepsilon^2)^2 + \frac{1 - k^2}{2}\varepsilon^2\big)$. Since the diameter of a convex body equals its maximum width $\max_\theta(h(\theta) + h(\theta + \pi))$, (2) follows immediately.

For (4), write $\phi_\varepsilon(\theta) := \arg z_\varepsilon(\theta) = \theta + \arctan\!\left(\frac{-k\varepsilon\sin(k\theta)}{1 - c\varepsilon^2 + \varepsilon\cos(k\theta)}\right)$. Then $\phi_\varepsilon(\theta) = \theta - k\varepsilon\sin(k\theta) + O(\varepsilon^2)$ in $C^\infty(S^1)$, so for small $\varepsilon > 0$ we have $\phi_\varepsilon'(\theta) = 1 - k^2\varepsilon\cos(k\theta) + O(\varepsilon^2) > 0$. Thus $\phi_\varepsilon : S^1 \to S^1$ is a $C^\infty$ diffeomorphism whose inverse satisfies $\theta_\varepsilon(\phi) = \phi + O(\varepsilon)$ in $C^\infty(S^1)$. Since $|z_\varepsilon(\theta)| = \sqrt{(1 - c\varepsilon^2 + \varepsilon\cos k\theta)^2 + k^2\varepsilon^2\sin^2 k\theta} = 1 + \varepsilon\cos(k\theta) + O(\varepsilon^2)$ in $C^\infty(S^1)$, composition gives
$$r_\varepsilon(\phi) = |z_\varepsilon(\theta_\varepsilon(\phi))| = 1 + \varepsilon\cos(k\phi + O(\varepsilon)) + O(\varepsilon^2) = 1 + \varepsilon\cos(k\phi) + O(\varepsilon^2)$$
in $C^\infty(S^1)$ (and in particular in $C^3(S^1)$). $\square$

---

### Step 2: Uniform Height Bound, BV Minimality, Calibration, and Varifold Convergence

Suppose for the sake of contradiction that there exists a sequence $\varepsilon_j \to 0^+$ for which (4.1) with $H = 1$ and $\varphi = 0$ admits a classical solution $u_j \in C^2(\Omega_{\varepsilon_j}) \cap C^0(\overline{\Omega_{\varepsilon_j}})$. Write $\Omega_j := \Omega_{\varepsilon_j}$, $\Gamma_j := \partial\Omega_j \times \{0\} \subset \mathbb{R}^3$, and $\Sigma_j := \{(x, u_j(x)) : x \in \Omega_j\} \subset \mathbb{R}^3$.

**Lemma 2 (Serrin–Rosenberg uniform height bound).**
*For every $j$, we have $-1 \le u_j(x) < 0$ for all $x \in \Omega_j$.*

*Proof.*
Let $N_j = (1 + |Du_j|^2)^{-1/2}(-Du_j, 1)$ be the upward unit normal on $\Sigma_j$. Since $\Sigma_j$ has constant mean curvature $H = 1$ with respect to $N_j$, the vertical coordinate $u_j = \langle X, e_3 \rangle$ and the upward normal component $\nu_3 := \langle N_j, e_3 \rangle = (1 + |Du_j|^2)^{-1/2} > 0$ satisfy the standard CMC identities on $\Sigma_j$:
$$\Delta_{\Sigma_j} u_j = 2\nu_3, \qquad \Delta_{\Sigma_j} \nu_3 + |A_j|^2 \nu_3 = 0,$$
where $|A_j|^2 = \kappa_1^2 + \kappa_2^2$ is the squared norm of the second fundamental form. By Cauchy–Schwarz, $|A_j|^2 \ge \frac{1}{2}(\kappa_1 + \kappa_2)^2 = 2H^2 = 2$. Hence the smooth function $w_j := u_j + \nu_3$ on $\Sigma_j$ satisfies
$$\Delta_{\Sigma_j} w_j = -( |A_j|^2 - 2)\nu_3 \le 0 \qquad \text{in } \Sigma_j.$$
Since $u_j \in C^0(\overline{\Omega_j})$ with $u_j|_{\partial\Omega_j} = 0$ and $\nu_3 > 0$ on $\Omega_j$, we have $\liminf_{x \to \partial\Omega_j} w_j(x) \ge 0$. By the minimum principle for superharmonic functions on $\Sigma_j$, $w_j \ge 0$ everywhere on $\Omega_j$. Evaluating at an interior minimum point $x_0 \in \Omega_j$ of $u_j$ (where $Du_j(x_0) = 0$, hence $\nu_3(x_0) = 1$) gives $u_j(x_0) + 1 \ge 0$, so $-1 \le u_j(x) < 0$ throughout $\Omega_j$. $\square$

For any bounded Lipschitz domain $U \subset \mathbb{R}^2$ and $v \in BV(U)$, define the nonparametric CMC energy functional
$$\mathcal{J}_U(v) := \int_U \sqrt{1 + |Dv|^2}\,dx + 2\int_U v\,dx + \int_{\partial U} |v|\,d\mathcal{H}^1,$$
where $\int_U \sqrt{1+|Dv|^2}\,dx$ denotes the area of the subgraph in the standard $BV$ sense. Let $u_0(x) := -\sqrt{1 - |x|^2}$ be the lower unit hemisphere $S^2_-$ over the unit disk $B_1 \subset \mathbb{R}^2$, which has $\mathrm{Area}(S^2_-) = 2\pi$, $\int_{B_1} u_0\,dx = -\frac{2\pi}{3}$, and $\mathcal{J}_{B_1}(u_0) = \frac{2\pi}{3}$.

**Lemma 3 (Minimality, calibration, and varifold convergence to $S^2_-$).**
1. *For every $j$ and every $v \in W^{1,1}(\Omega_j) \cap C^0(\overline{\Omega_j})$ with $v|_{\partial\Omega_j} = 0$,*
   $$\int_{\Omega_j} \sqrt{1 + |Du_j|^2}\,dx + 2\int_{\Omega_j} u_j\,dx \le \int_{\Omega_j} \sqrt{1 + |Dv|^2}\,dx + 2\int_{\Omega_j} v\,dx.$$
   *In particular, $u_j \in W^{1,1}(\Omega_j)$ and $\mathrm{Area}(\Sigma_j) = \int_{\Omega_j}\sqrt{1+|Du_j|^2}\,dx < \infty$.*
2. *Extending $u_j \equiv 0$ outside $\Omega_j$, we have $u_j \to u_0$ in $L^1(\mathbb{R}^2)$, $\mathcal{J}_{\Omega_j}(u_j) \to \mathcal{J}_{B_1}(u_0) = \frac{2\pi}{3}$, and $\mathrm{Area}(\Sigma_j) \to \mathrm{Area}(S^2_-) = 2\pi$.*
3. *As Radon measures on $\mathbb{R}^3$, $\mathcal{H}^2 \llcorner \Sigma_j \rightharpoonup \mathcal{H}^2 \llcorner S^2_-$ weakly.*

*Proof.*
*(1)* First let $v \in C_c^1(\Omega_j)$ be supported in a compact subset $K \Subset \Omega_j$. By Sard's theorem, there exist regular values $\delta \downarrow 0$ of $-u_j$ so small that $K \Subset \Omega_{j,\delta} := \{x \in \Omega_j : u_j(x) < -\delta\}$. Since $u_j$ is smooth up to the smooth boundary $\partial\Omega_{j,\delta}$ where $u_j = -\delta$ and $v = 0$, convexity of $p \mapsto \sqrt{1 + |p|^2}$ with $Tu_j := Du_j / \sqrt{1+|Du_j|^2}$ and $\mathrm{div}(Tu_j) = 2$ gives
$$\begin{aligned}
\int_{\Omega_{j,\delta}} \sqrt{1+|Dv|^2}\,dx - \int_{\Omega_{j,\delta}} \sqrt{1+|Du_j|^2}\,dx
&\ge \int_{\Omega_{j,\delta}} \langle Tu_j, Dv - Du_j \rangle\,dx \\
&= -2\int_{\Omega_{j,\delta}} (v - u_j)\,dx + \int_{\partial\Omega_{j,\delta}} \langle Tu_j, \nu \rangle (0 + \delta)\,ds \\
&= -2\int_{\Omega_{j,\delta}} (v - u_j)\,dx + 2\delta |\Omega_{j,\delta}|.
\end{aligned}$$
As $\delta \downarrow 0$, $2\delta|\Omega_{j,\delta}| \to 0$, and monotone/dominated convergence (using Lemma 2) yields
$$\int_{\Omega_j} \sqrt{1+|Du_j|^2}\,dx + 2\int_{\Omega_j} u_j\,dx \le \int_{\Omega_j} \sqrt{1+|Dv|^2}\,dx + 2\int_{\Omega_j} v\,dx.$$
Taking $v \equiv 0$ immediately gives $\mathrm{Area}(\Sigma_j) \le |\Omega_j| - 2\int_{\Omega_j} u_j\,dx \le 3|\Omega_j| < 3\pi$, so $u_j \in W^{1,1}(\Omega_j)$. Since $C_c^1(\Omega_j)$ is dense in $W_0^{1,1}(\Omega_j)$ (and any $v \in W^{1,1}(\Omega_j) \cap C^0(\overline{\Omega_j})$ vanishing on $\partial\Omega_j$ belongs to $W_0^{1,1}(\Omega_j)$), passing to the limit establishes (1) for all such $v$.

*(2)* Let $R_j := 1 - \varepsilon_j - c\varepsilon_j^2$, so $B_{R_j} \Subset \Omega_j$ and $R_j \to 1$. Testing (1) with the Lipschitz function $v_j(x) := -\sqrt{R_j^2 - |x|^2}$ on $B_{R_j}$ and $v_j(x) := 0$ on $\Omega_j \setminus B_{R_j}$ yields
$$\limsup_{j\to\infty} \mathcal{J}_{\Omega_j}(u_j) \le \lim_{j\to\infty} \left(\int_{B_{R_j}} \sqrt{1 + |Dv_j|^2}\,dx + 2\int_{B_{R_j}} v_j\,dx + |\Omega_j \setminus B_{R_j}|\right) = \frac{2\pi}{3} = \mathcal{J}_{B_1}(u_0).$$
Extend $u_j$ by $0$ outside $\Omega_j$ to $B_2$. By Lemma 2 and $\mathrm{Area}(\Sigma_j) < 3\pi$, the sequence $(u_j)$ is uniformly bounded in $L^\infty(B_2) \cap BV(B_2)$. By $BV$ compactness, any subsequence has a further subsequence converging in $L^1(B_2)$ to some $u_\infty \in BV(B_2)$ with $-1 \le u_\infty \le 0$ and $\mathrm{supp}(u_\infty) \subseteq \overline{B_1}$. By lower semicontinuity of the nonparametric area functional in $BV(B_2)$ (where $\int_{B_2} \sqrt{1 + |Du_j|^2}\,dx = \int_{\Omega_j} \sqrt{1+|Du_j|^2}\,dx + |B_2 \setminus \Omega_j|$ because $u_j$ is continuous across $\partial\Omega_j$):
$$\mathcal{J}_{B_1}(u_\infty) = \int_{B_2} \sqrt{1+|Du_\infty|^2}\,dx - |B_2 \setminus B_1| + 2\int_{B_1} u_\infty\,dx \le \liminf_{j\to\infty} \mathcal{J}_{\Omega_j}(u_j) \le \mathcal{J}_{B_1}(u_0).$$
We now calibrate $\mathcal{J}_{B_1}$ by the smooth vector field $T_0(x) := x$ on $\overline{B_1}$, which satisfies $T_0 = Du_0 / \sqrt{1+|Du_0|^2}$, $\mathrm{div}(T_0) = 2$ in $B_1$, $|T_0| < 1$ in $B_1$, and $\langle T_0, \nu \rangle = 1$ on $\partial B_1$. For any $v \in BV(B_1)$ with $v \le 0$ (extending $v = 0$ outside $B_1$), the Anzellotti pairing / divergence theorem on $B_1$ yields $\int_{B_1} \langle T_0, Dv \rangle = -2\int_{B_1} v\,dx + \int_{\partial B_1} v^-\,d\mathcal{H}^1$, while $\int_{B_1} \langle T_0, Du_0 \rangle = -2\int_{B_1} u_0\,dx$. Since $v^- \le 0$, we have $|v^-| + v^- = 0$ on $\partial B_1$, and therefore
$$\mathcal{J}_{B_1}(v) - \mathcal{J}_{B_1}(u_0) = \int_{B_1} \Big(\sqrt{1 + |Dv|^2} - \sqrt{1 + |Du_0|^2} - \langle T_0, Dv - Du_0 \rangle\Big) \ge 0.$$
More explicitly, writing $Dv = \nabla v\,dx + D^s v$ (Lebesgue decomposition), the nonnegative density $\sqrt{1 + |\nabla v|^2} - \sqrt{1 + |Du_0|^2} - \langle T_0, \nabla v - Du_0 \rangle$ vanishes if and only if $\nabla v = Du_0$ a.e., and the singular part $|D^s v| - \langle T_0, D^s v \rangle \ge (1 - |T_0|)|D^s v|$ vanishes in $B_1$ (where $|T_0| < 1$) if and only if $D^s v = 0$ in $B_1$. Thus $\mathcal{J}_{B_1}(u_\infty) \le \mathcal{J}_{B_1}(u_0)$ forces $Du_\infty = Du_0$ as measures on $B_1$, so $u_\infty = u_0 - C$ for a constant $C \ge 0$. Because $-1 \le u_\infty \le 0$ a.e. and $\mathrm{ess\,inf}_{B_1} u_0 = -1$, we must have $C = 0$, i.e., $u_\infty = u_0$ a.e. Since the limit $u_0$ is unique, the full sequence satisfies $u_j \to u_0$ in $L^1(B_2)$, $\mathcal{J}_{\Omega_j}(u_j) \to \mathcal{J}_{B_1}(u_0) = \frac{2\pi}{3}$, and consequently
$$\mathrm{Area}(\Sigma_j) = \mathcal{J}_{\Omega_j}(u_j) - 2\int_{\Omega_j} u_j\,dx \longrightarrow \frac{2\pi}{3} - 2\!\left(-\frac{2\pi}{3}\right) = 2\pi = \mathrm{Area}(S^2_-).$$

*(3)* The subgraphs $E_j := \{(x, z) \in \Omega_j \times (-2, 0) : z > u_j(x)\}$ converge in $L^1(\mathbb{R}^3)$ to the hemisphere region $E_0 := \{(x, z) \in B_1 \times (-2, 0) : z > u_0(x)\}$, with $\partial E_j \cap \{z < 0\} = \Sigma_j$ and $\partial E_0 \cap \{z < 0\} = S^2_- \setminus \partial S^2_-$. For every open set $U \subset \mathbb{R}^3$, lower semicontinuity of perimeter on $U \cap \{z < 0\}$ gives $\liminf_{j\to\infty} \mathcal{H}^2(\Sigma_j \cap U) \ge \mathcal{H}^2(S^2_- \cap U)$. Since the total masses also converge ($\mathcal{H}^2(\Sigma_j) \to \mathcal{H}^2(S^2_-)$), Portmanteau's theorem implies weak convergence of Radon measures $\mathcal{H}^2 \llcorner \Sigma_j \rightharpoonup \mathcal{H}^2 \llcorner S^2_-$. $\square$

---

### Step 3: Varifold First Variation, Boundary Regularity, and $C^{2,\alpha}$ Convergence to $S^2_-$

To apply Allard's Boundary Regularity Theorem without assuming a priori that $u_j \in C^1(\overline{\Omega_j})$, we verify the exact first variation identity for the rectifiable 2-varifold $V_j := |\Sigma_j|$ on all vector fields vanishing along $\Gamma_j = \partial\Omega_j \times \{0\}$.

**Lemma 4 (First variation up to the boundary).**
*For every $j$ and every vector field $Y \in C_c^1(\mathbb{R}^3; \mathbb{R}^3)$ with $Y|_{\Gamma_j} \equiv 0$,*
$$\delta V_j(Y) := \int_{\Sigma_j} \mathrm{div}_{\Sigma_j} Y\,d\mathcal{H}^2 = -\int_{\Sigma_j} \langle Y, \vec{H}_j \rangle\,d\mathcal{H}^2,$$
*where $\vec{H}_j = 2N_j$ is the mean curvature vector of $\Sigma_j$ (so $|\vec{H}_j| \equiv 2$).*

*Proof.*
Decompose $Y(x, z) = Y_1(x, z) + Y_2^3(x) e_3 + Y_2^h(x)$, where $Y_1(x, z) := Y(x, z) - Y(x, 0)$ vanishes on the entire plane $\{z = 0\}$, and $Y_2^3 \in C_c^1(\mathbb{R}^2; \mathbb{R})$ and $Y_2^h \in C_c^1(\mathbb{R}^2; \mathbb{R}^2)$ are the vertical and horizontal components of $Y(x, 0)$, both vanishing on $\partial\Omega_j$. We check each piece separately:
1. *Piece $Y_1$ (vanishing on $\{z = 0\}$):* Choose $\chi_\delta \in C^\infty(\mathbb{R})$ with $\chi_\delta(z) = 0$ for $z \ge -\delta/2$, $\chi_\delta(z) = 1$ for $z \le -\delta$, and $0 \le -\chi_\delta'(z) \le 3/\delta$. Since $\chi_\delta(z) Y_1$ has compact support inside $\Sigma_j$ (as $u_j \in C^0(\overline{\Omega_j})$ with $u_j|_{\partial\Omega_j} = 0$), the classical first variation on the smooth CMC surface $\Sigma_j$ gives
   $$\int_{\Sigma_j} \chi_\delta(z)\,\mathrm{div}_{\Sigma_j} Y_1\,d\mathcal{H}^2 + \int_{\Sigma_j} \chi_\delta'(z) \langle Y_1, \nabla_{\Sigma_j} z \rangle\,d\mathcal{H}^2 = -\int_{\Sigma_j} \chi_\delta(z)\langle Y_1, \vec{H}_j \rangle\,d\mathcal{H}^2.$$
   On $\{-\delta < z < 0\}$, we have $|Y_1(x, z)| \le \|D Y_1\|_\infty |z| \le C\delta$ and $|\nabla_{\Sigma_j} z|\,d\mathcal{H}^2 = |Du_j|\,dx \le d\mathcal{H}^2$, so the boundary cutoff term is bounded in magnitude by $3C\,\mathcal{H}^2(\Sigma_j \cap \{-\delta < z < 0\}) \to 0$ as $\delta \downarrow 0$ (since $\mathcal{H}^2(\Sigma_j) < \infty$). Dominated convergence gives $\delta V_j(Y_1) = -\int_{\Sigma_j}\langle Y_1, \vec{H}_j \rangle\,d\mathcal{H}^2$.
2. *Piece $Y_2^3(x) e_3$ ($Y_2^3|_{\partial\Omega_j} = 0$):* Directly on the graph, $\int_{\Sigma_j} \mathrm{div}_{\Sigma_j}(Y_2^3 e_3)\,d\mathcal{H}^2 = \int_{\Omega_j} \langle Tu_j, DY_2^3 \rangle\,dx$. Since $Y_2^3 \in W_0^{1,1}(\Omega_j)$ and $|Tu_j| \le 1 \in L^\infty(\Omega_j)$, approximating $Y_2^3$ in $W_0^{1,1}(\Omega_j)$ by $\phi_m \in C_c^\infty(\Omega_j)$ yields
   $$\int_{\Omega_j} \langle Tu_j, DY_2^3 \rangle\,dx = \lim_{m\to\infty} \int_{\Omega_j} \langle Tu_j, D\phi_m \rangle\,dx = -2\int_{\Omega_j} Y_2^3\,dx = -\int_{\Sigma_j} \langle Y_2^3 e_3, \vec{H}_j \rangle\,d\mathcal{H}^2.$$
3. *Piece $Y_2^h(x)$ ($Y_2^h|_{\partial\Omega_j} = 0$):* Let $\psi_t : \overline{\Omega_j} \to \overline{\Omega_j}$ ($|t| \ll 1$) be the smooth flow generated by $Y_2^h$, which fixes $\partial\Omega_j$ pointwise. For each $t$, $v_t(y) := u_j(\psi_t^{-1}(y))$ belongs to $W^{1,1}(\Omega_j) \cap C^0(\overline{\Omega_j})$ with $v_t|_{\partial\Omega_j} = 0$, and its graph is the pushed-forward surface $(\psi_t \times \mathrm{id})(\Sigma_j)$. By Lemma 3(1), the smooth function
   $$F(t) := \mathrm{Area}\big((\psi_t \times \mathrm{id})(\Sigma_j)\big) + 2\int_{\Omega_j} v_t(y)\,dy = \mathrm{Area}\big((\psi_t \times \mathrm{id})(\Sigma_j)\big) + 2\int_{\Omega_j} u_j(x)\det(D\psi_t(x))\,dx$$
   attains a global minimum at $t = 0$. Differentiating at $t = 0$ and integrating by parts (valid since $u_j \in W^{1,1}(\Omega_j)$ and $Y_2^h \in C_c^1(\mathbb{R}^2)$ vanishes on $\partial\Omega_j$) gives
   $$0 = F'(0) = \int_{\Sigma_j} \mathrm{div}_{\Sigma_j} Y_2^h\,d\mathcal{H}^2 + 2\int_{\Omega_j} u_j\,\mathrm{div}_{\mathbb{R}^2} Y_2^h\,dx = \int_{\Sigma_j} \mathrm{div}_{\Sigma_j} Y_2^h\,d\mathcal{H}^2 - 2\int_{\Omega_j} \langle Du_j, Y_2^h \rangle\,dx.$$
   Since $\langle Y_2^h, \vec{H}_j \rangle\,d\mathcal{H}^2 = \langle Y_2^h, -2Du_j \rangle\,dx$, this reads $\delta V_j(Y_2^h) = -\int_{\Sigma_j} \langle Y_2^h, \vec{H}_j \rangle\,d\mathcal{H}^2$.

Summing the three pieces completes the proof. $\square$

**Lemma 5 (Smooth normal-graph representation over $\overline{S^2_-}$).**
*Fix $\alpha \in (0, 1)$. For all sufficiently large $j$, $\overline{\Sigma_j}$ is a smooth radial graph*
$$X_j(p) = \big(1 + \eta_j(p)\big) p, \qquad p \in \overline{S^2_-},$$
*with $\eta_j \in C^\infty(\overline{S^2_-})$, $\|\eta_j\|_{C^{2,\alpha}(\overline{S^2_-})} \to 0$ as $j \to \infty$, boundary trace $\eta_j|_{\partial S^2_-}(\phi) = r_{\varepsilon_j}(\phi) - 1$, and exact graphical sign condition*
$$\partial_t \eta_j(0, \phi) \le 0 \qquad \text{for all } \phi \in S^1, \tag{3.1}$$
*where $(t, \phi) \in [0, 1] \times S^1$ parametrizes $S^2_-$ by $p(t, \phi) = (\sqrt{1 - t^2}\cos\phi,\; \sqrt{1 - t^2}\sin\phi,\; -t)$.*

*Proof.*
By Lemma 4, each $V_j = |\Sigma_j|$ is a rectifiable 2-varifold with multiplicity $\Theta^2(\|V_j\|, x) = 1$ on $\Sigma_j$, real-analytic boundary $\Gamma_j = \partial\Omega_j \times \{0\}$, and bounded generalized mean curvature $|\vec{H}_j| \equiv 2 \in L^\infty$. Moreover, $\Gamma_j \to \partial S^2_-$ in $C^\infty$ and $\mathcal{H}^2 \llcorner \Sigma_j \rightharpoonup \mathcal{H}^2 \llcorner S^2_-$ weakly by Lemma 3(3).

First, the supports converge in Hausdorff distance: $\mathrm{supp}\|V_j\| = \overline{\Sigma_j} \to \overline{S^2_-}$. Indeed, if there existed $x_j \in \Sigma_j$ with $\mathrm{dist}(x_j, \overline{S^2_-}) \ge \delta_1 > 0$, then for $r := \min(\delta_1/2, 1/4)$ the ball $B_r(x_j)$ is disjoint from $\Gamma_j$ (for large $j$) and from $\overline{S^2_-}$; the interior monotonicity formula for varifolds with $|\vec{H}_j| \equiv 2$ gives $\mathcal{H}^2(\Sigma_j \cap B_r(x_j)) \ge c_0 r^2 > 0$, contradicting $\mathcal{H}^2(\Sigma_j \cap \overline{B_r(x_j)}) \to 0$ by upper semicontinuity of weak convergence on compact sets.

Next, let $\varepsilon_A > 0$ be the universal constant in Allard's Boundary Regularity Theorem (Allard, *Ann. of Math.* 101 (1975), Section 4.13). By Archimedes' area formula, every $b \in \partial S^2_-$ has exact boundary area ratio $\mathcal{H}^2(S^2_- \cap B_r(b)) / (\pi r^2) = \frac{1}{2}$ for all $0 < r \le 1$. Choose $r_0 \in (0, 1/2)$ so that $2r_0$ and $\kappa_{\max}(\Gamma_j) r_0$ lie below the Allard curvature threshold for all large $j$. We claim that for all sufficiently large $j$,
$$\frac{\mathcal{H}^2(\Sigma_j \cap B_{r_0}(b))}{\pi r_0^2} < \frac{1}{2} + \varepsilon_A \qquad \text{uniformly for all } b \in \Gamma_j.$$
Otherwise, along a subsequence there exist $b_j \in \Gamma_j$ with $b_j \to b_* \in \partial S^2_-$ and $\mathcal{H}^2(\Sigma_j \cap B_{r_0}(b_j)) \ge (\frac{1}{2} + \varepsilon_A)\pi r_0^2$. For any $\rho \in (r_0, 1)$, $B_{r_0}(b_j) \subset \overline{B_\rho(b_*)}$ for large $j$, so upper semicontinuity of weak convergence on closed balls yields $\frac{1}{2}\pi\rho^2 = \mathcal{H}^2(S^2_- \cap \overline{B_\rho(b_*)}) \ge \limsup_j \mathcal{H}^2(\Sigma_j \cap B_{r_0}(b_j)) \ge (\frac{1}{2} + \varepsilon_A)\pi r_0^2$; letting $\rho \downarrow r_0$ gives a contradiction.
By Allard's Boundary Regularity Theorem (1975) near $\Gamma_j$ and Allard's Interior Regularity Theorem (1972) on compact subsets of $S^2_-$, the surfaces $\overline{\Sigma_j}$ have uniform $C^{1,\beta}$ bounds up to the boundary (for some $\beta \in (0, 1)$) and converge in $C^{1,\beta'}$ ($\forall \beta' < \beta$) to $\overline{S^2_-}$. Consequently, for all large $j$, radial projection $x \mapsto x/|x|$ maps $\overline{\Sigma_j}$ diffeomorphically onto $\overline{S^2_-}$, yielding the smooth radial graph representation $X_j(p) = (1 + \eta_j(p)) p$ with $\|\eta_j\|_{C^{1,\beta'}(\overline{S^2_-})} \to 0$ and $\eta_j(0, \phi) = r_{\varepsilon_j}(\phi) - 1$.

Because $\mathcal{H}(\eta_j) = 1$ is a uniformly elliptic quasilinear second-order PDE for $\eta_j$ on $\overline{S^2_-}$ (non-degenerate up to and including $\partial S^2_-$) with $C^\infty$ Dirichlet boundary data $r_{\varepsilon_j} - 1 \to 0$ in $C^\infty(\partial S^2_-)$, standard elliptic boundary Schauder estimates (Gilbarg–Trudinger, Theorems 6.6 and 6.19) yield $\eta_j \in C^\infty(\overline{S^2_-})$ and $\|\eta_j\|_{C^{2,\alpha}(\overline{S^2_-})} \to 0$.

Finally, because $\Sigma_j = \mathrm{graph}(u_j)$ lies inside the vertical cylinder $\overline{\Omega_j} \times \mathbb{R}$ and $\Omega_j$ is star-shaped with polar boundary $r = r_{\varepsilon_j}(\phi)$, for every $\phi \in S^1$ and every $t \in [0, 1]$ the horizontal radius $R_j(t, \phi) := \sqrt{1 - t^2}(1 + \eta_j(t, \phi))$ satisfies $R_j(t, \phi) \le r_{\varepsilon_j}(\phi) = R_j(0, \phi)$. Differentiating at $t = 0^+$ yields $\partial_t \eta_j(0, \phi) = \partial_t R_j(0, \phi) \le 0$. $\square$

---

### Step 4: Exact Jacobi Spectrum, Exact Flux Formula, and Linear Rate $\|\eta_j\|_{C^{2,\alpha}} = O(\varepsilon_j)$

In the radial parametrization $X(p) = (1 + \eta(p)) p$ over $\overline{S^2_-}$, the inward mean curvature $\mathcal{H}(\eta)$ is a smooth real-analytic function of $(\eta, \nabla_{S^2}\eta, \nabla_{S^2}^2\eta)$ on the ball $\|\eta\|_{C^1(\overline{S^2_-})} < \frac{1}{2}$, with $\mathcal{H}(0) = 1$ and Fréchet derivative $D\mathcal{H}(0)\eta = -\frac{1}{2}(\Delta_{S^2} + 2)\eta$. Writing $L := \Delta_{S^2} + 2$, the CMC equation $\mathcal{H}(\eta_j) = 1$ takes the form
$$L\eta_j = \mathcal{Q}(\eta_j) \quad \text{in } S^2_-, \qquad \eta_j\big|_{\partial S^2_-} = g_j := r_{\varepsilon_j} - 1, \tag{3.2}$$
where by Taylor's theorem in $C^{2,\alpha}(\overline{S^2_-}) \to C^{0,\alpha}(\overline{S^2_-})$ there exist $\delta_0, C_0 > 0$ such that
$$\|\mathcal{Q}(\eta)\|_{C^{0,\alpha}(\overline{S^2_-})} \le C_0 \|\eta\|_{C^{2,\alpha}(\overline{S^2_-})}^2 \qquad \text{whenever } \|\eta\|_{C^{2,\alpha}(\overline{S^2_-})} \le \delta_0. \tag{3.3}$$

**Lemma 6 (Dirichlet kernel of $L$, Schauder isomorphism, and exact homogeneous mode $f_k$).**
1. *The Dirichlet kernel $\ker(L) := \{v \in C^{2,\alpha}(\overline{S^2_-}) : Lv = 0,\; v|_{\partial S^2_-} = 0\}$ is 1-dimensional and spanned by $\psi_0(t, \phi) := t$.*
2. *There exists a constant $C_1 > 0$ such that for every $v \in C^{2,\alpha}(\overline{S^2_-})$ satisfying $\int_{S^2_-} t v\,dA = 0$,*
   $$\|v\|_{C^{2,\alpha}(\overline{S^2_-})} \le C_1\Big(\|Lv\|_{C^{0,\alpha}(\overline{S^2_-})} + \|v|_{\partial S^2_-}\|_{C^{2,\alpha}(\partial S^2_-)}\Big). \tag{3.4}$$
3. *For every integer $k \ge 1$, the function*
   $$f_k(t) := \frac{k + t}{k}\left(\frac{1 - t}{1 + t}\right)^{k/2}, \qquad t \in [0, 1],$$
   *defines a smooth function $w_k(t, \phi) := f_k(t)\cos(k\phi) \in C^\infty(\overline{S^2_-})$ satisfying $L w_k = 0$ in $S^2_-$, $\int_{S^2_-} t w_k\,dA = 0$, $w_k(0, \phi) = \cos(k\phi)$, and*
   $$f_k'(0) = -\frac{k^2 - 1}{k}.$$

*Proof.*
*(1)* The Dirichlet eigenfunctions of $-\Delta_{S^2}$ on the hemisphere $S^2_-$ are precisely the spherical harmonics on $S^2$ that are odd under reflection $t \mapsto -t$, corresponding to eigenvalues $\ell(\ell + 1)$ with $\ell \ge |m|$ and $\ell - |m|$ odd. The only pair with $\ell(\ell + 1) \le 2$ is $(\ell, m) = (1, 0)$, giving the simple eigenvalue $\lambda_1(S^2_-) = 2$ with eigenfunction $\psi_0(t) = t$ (and $\lambda_2(S^2_-) = 6 > 2$).

*(2)* Standard Schauder boundary estimates give $\|v\|_{C^{2,\alpha}} \le C(\|Lv\|_{C^{0,\alpha}} + \|v|_{\partial S^2_-}\|_{C^{2,\alpha}} + \|v\|_{L^2})$. If (3.4) failed, there would exist a sequence $v_n$ with $\int_{S^2_-} t v_n\,dA = 0$, $\|v_n\|_{C^{2,\alpha}} = 1$, and $\|Lv_n\|_{C^{0,\alpha}} + \|v_n|_{\partial S^2_-}\|_{C^{2,\alpha}} \to 0$. By Arzelà–Ascoli, a subsequence converges in $C^2(\overline{S^2_-})$ to some $v \in \ker(L)$ with $\int_{S^2_-} t v\,dA = 0$, forcing $v \equiv 0$, which contradicts $\|v_n\|_{C^{2,\alpha}} = 1$ via the Schauder estimate.

*(3)* In $(t, \phi)$-coordinates on $S^2_-$, $\Delta_{S^2} u = \partial_t((1-t^2)\partial_t u) + (1-t^2)^{-1}\partial_\phi^2 u$. Setting $u_k(t) := ((1-t)/(1+t))^{k/2}$, we have $(1-t^2) u_k'(t) = -k u_k(t)$. Differentiating $f_k(t) = \frac{k+t}{k} u_k(t)$ gives $(1-t^2) f_k'(t) = \frac{1}{k}(1 - k^2 - kt - t^2) u_k(t)$, and differentiating once more yields
$$\big((1 - t^2) f_k'(t)\big)' = \frac{u_k(t)}{k(1 - t^2)}\Big[-k(1 - k^2 - kt - t^2) - (k + 2t)(1 - t^2)\Big] = \left(\frac{k^2}{1 - t^2} - 2\right) f_k(t).$$
Thus $L(f_k(t)\cos(k\phi)) = 0$ on $S^2_-$. Near the south pole $t = 1$, $\sin^k\theta\,\cos(k\phi) = (1-t^2)^{k/2}\cos(k\phi) = \mathrm{Re}((x + iy)^k)$ is a smooth harmonic polynomial, and $f_k(t)\cos(k\phi) = \frac{k+t}{k(1+t)^k}(1-t^2)^{k/2}\cos(k\phi)$ is smooth at $t = 1$. Orthogonality to $t$ holds because $\int_0^{2\pi}\cos(k\phi)\,d\phi = 0$. Finally, $f_k(0) = 1$ and $f_k'(0) = \frac{1}{k} - k = -\frac{k^2 - 1}{k}$. $\square$

**Lemma 7 (Exact conormal flux formula and $O(\varepsilon_j)$ decay).**
*For every sufficiently large $j$:*
1. *The classical CMC flux formula on the smooth surface $\overline{\Sigma_j}$ reads*
   $$2|\Omega_j| = \int_0^{2\pi} \frac{\sqrt{r_{\varepsilon_j}(\phi)^2 + r_{\varepsilon_j}'(\phi)^2}}{\sqrt{1 + \dfrac{\partial_t \eta_j(0, \phi)^2}{r_{\varepsilon_j}(\phi)^2 + r_{\varepsilon_j}'(\phi)^2}}}\,d\phi. \tag{3.5}$$
2. *Decomposing $\eta_j = -\beta_j t + \tilde{\eta}_j$ with $\int_{S^2_-} t \tilde{\eta}_j\,dA = 0$, we have $|\beta_j| = O(\varepsilon_j)$ and $\|\eta_j\|_{C^{2,\alpha}(\overline{S^2_-})} = O(\varepsilon_j)$.*

*Proof.*
*(1)* On $\Sigma_j$ (which is smooth up to $\Gamma_j$ by Lemma 5), the flux identity $\int_{\partial\Sigma_j} \langle -\nu_j, e_3 \rangle\,ds = 2H|\Omega_j| = 2|\Omega_j|$ holds, where $\nu_j$ is the inward unit conormal along $\partial\Sigma_j$ (pointing into $\{z < 0\}$). At $t = 0$, writing $r(\phi) := r_{\varepsilon_j}(\phi) = 1 + g_j(\phi)$, we have
$$\partial_\phi X_j(0, \phi) = r'(\phi)\hat{r} + r(\phi)\hat{\phi}, \qquad \partial_t X_j(0, \phi) = \partial_t\eta_j(0, \phi)\hat{r} - r(\phi) e_3.$$
The outward horizontal unit normal to $\partial\Omega_j$ is $\hat{n} = (r^2 + r'^2)^{-1/2}(r\hat{r} - r'\hat{\phi})$. Projecting $\partial_t X_j(0, \phi)$ onto $\mathrm{span}(\hat{n}, e_3)$ produces the vector orthogonal to $\partial_\phi X_j(0, \phi)$ pointing into $\Sigma_j$:
$$V_j(\phi) = \frac{r(\phi)\,\partial_t\eta_j(0, \phi)}{\sqrt{r(\phi)^2 + r'(\phi)^2}}\hat{n} - r(\phi) e_3.$$
Normalizing $\nu_j = V_j / |V_j|$ cancels $r(\phi) > 0$ and gives $-\langle \nu_j, e_3 \rangle = \big(1 + \frac{\partial_t\eta_j(0,\phi)^2}{r(\phi)^2 + r'(\phi)^2}\big)^{-1/2}$. Multiplying by $ds = \sqrt{r(\phi)^2 + r'(\phi)^2}\,d\phi$ yields (3.5).

*(2)* Since $r_{\varepsilon_j} \to 1$ in $C^\infty$ and $\partial_t\eta_j(0, \cdot) \to 0$ uniformly, for all large $j$ the ratio $s_j(\phi)^2 := \frac{\partial_t\eta_j(0,\phi)^2}{r_{\varepsilon_j}(\phi)^2 + r_{\varepsilon_j}'(\phi)^2}$ is uniformly small, so $(1 + s_j^2)^{-1/2} \le 1 - \frac{1}{4}s_j^2$. Subtracting (3.5) from $L(\partial\Omega_j) = \int_0^{2\pi}\sqrt{r_{\varepsilon_j}^2 + r_{\varepsilon_j}'^2}\,d\phi$ and applying Lemma 1(3) gives
$$\frac{1}{4}\int_0^{2\pi} \frac{\partial_t\eta_j(0, \phi)^2}{\sqrt{r_{\varepsilon_j}(\phi)^2 + r_{\varepsilon_j}'(\phi)^2}}\,d\phi \le L(\partial\Omega_j) - 2|\Omega_j| = 2\pi\!\left(c + \frac{k^2 - 1}{2}\right)\varepsilon_j^2 + O(\varepsilon_j^4).$$
Hence $\|\partial_t\eta_j(0, \cdot)\|_{L^2(S^1)} \le C_2 \varepsilon_j$.

On the other hand, since $L t = 0$, $t|_{\partial S^2_-} = 0$, and $\int_{S^2_-} t \tilde{\eta}_j\,dA = 0$, equations (3.2)–(3.4) and Lemma 1(4) give
$$\|\tilde{\eta}_j\|_{C^{2,\alpha}} \le C_1\big(\|\mathcal{Q}(\eta_j)\|_{C^{0,\alpha}} + \|g_j\|_{C^{2,\alpha}(S^1)}\big) \le C_3\big(\varepsilon_j + \beta_j^2 + \|\tilde{\eta}_j\|_{C^{2,\alpha}}^2\big).$$
Because $\|\tilde{\eta}_j\|_{C^{2,\alpha}} \to 0$, for all large $j$ we absorb $C_3\|\tilde{\eta}_j\|_{C^{2,\alpha}}^2 \le \frac{1}{2}\|\tilde{\eta}_j\|_{C^{2,\alpha}}$ to obtain
$$\|\tilde{\eta}_j\|_{C^{2,\alpha}} \le 2C_3(\varepsilon_j + \beta_j^2).$$
Finally, $\partial_t\eta_j(0, \phi) = -\beta_j + \partial_t\tilde{\eta}_j(0, \phi)$ implies by the triangle inequality in $L^2(S^1)$ that
$$\sqrt{2\pi}\,|\beta_j| \le \|\partial_t\eta_j(0, \cdot)\|_{L^2(S^1)} + \sqrt{2\pi}\,\|\tilde{\eta}_j\|_{C^{2,\alpha}} \le C_2\varepsilon_j + 2\sqrt{2\pi}\,C_3(\varepsilon_j + \beta_j^2).$$
Since $|\beta_j| \to 0$, absorbing the $\beta_j^2$ term for large $j$ yields $|\beta_j| = O(\varepsilon_j)$, hence $\|\tilde{\eta}_j\|_{C^{2,\alpha}} = O(\varepsilon_j)$ and $\|\eta_j\|_{C^{2,\alpha}(\overline{S^2_-})} = O(\varepsilon_j)$. $\square$

---

### Step 5: First-Order Asymptotic Profile and Contradiction

Define $\alpha_j := \beta_j / \varepsilon_j$ (bounded by Lemma 7(2)) and the remainder
$$R_j(t, \phi) := \tilde{\eta}_j(t, \phi) - \varepsilon_j f_k(t)\cos(k\phi).$$
By Lemma 6(3), $\int_{S^2_-} t R_j\,dA = 0$, $L R_j = L\tilde{\eta}_j = \mathcal{Q}(\eta_j)$, and $R_j|_{\partial S^2_-}(\phi) = r_{\varepsilon_j}(\phi) - 1 - \varepsilon_j\cos(k\phi)$. By (3.3), Lemma 7(2), and Lemma 1(4):
$$\|L R_j\|_{C^{0,\alpha}(\overline{S^2_-})} \le C_0 \|\eta_j\|_{C^{2,\alpha}}^2 = O(\varepsilon_j^2), \qquad \|R_j|_{\partial S^2_-}\|_{C^{2,\alpha}(S^1)} = O(\varepsilon_j^2).$$
Applying the Schauder isomorphism (3.4) to $R_j$ yields $\|R_j\|_{C^{2,\alpha}(\overline{S^2_-})} = O(\varepsilon_j^2)$. Consequently,
$$\eta_j(t, \phi) = \varepsilon_j\big(-\alpha_j t + f_k(t)\cos(k\phi)\big) + O(\varepsilon_j^2) \qquad \text{in } C^{2,\alpha}(\overline{S^2_-}),$$
and evaluating $\partial_t\eta_j$ along the equator $t = 0$ via $f_k'(0) = -\frac{k^2 - 1}{k}$ gives uniformly on $S^1$:
$$\partial_t\eta_j(0, \phi) = \varepsilon_j\!\left(-\alpha_j - \frac{k^2 - 1}{k}\cos(k\phi)\right) + O(\varepsilon_j^2). \tag{3.6}$$

Now expand the exact flux formula (3.5) to order $\varepsilon_j^2$. Using $(1 + s^2)^{-1/2} = 1 - \frac{1}{2}s^2 + O(s^4)$, $\sqrt{r_{\varepsilon_j}^2 + r_{\varepsilon_j}'^2} = 1 + O(\varepsilon_j)$, and (3.6), we obtain
$$\begin{aligned}
L(\partial\Omega_j) - 2|\Omega_j|
&= \int_0^{2\pi} \left(1 - \frac{1}{\sqrt{1 + \dfrac{\partial_t\eta_j(0,\phi)^2}{r_{\varepsilon_j}(\phi)^2 + r_{\varepsilon_j}'(\phi)^2}}}\right)\sqrt{r_{\varepsilon_j}(\phi)^2 + r_{\varepsilon_j}'(\phi)^2}\,d\phi \\
&= \frac{\varepsilon_j^2}{2}\int_0^{2\pi} \left(-\alpha_j - \frac{k^2 - 1}{k}\cos(k\phi)\right)^2 d\phi + O(\varepsilon_j^3) \\
&= \pi\varepsilon_j^2\!\left(\alpha_j^2 + \frac{(k^2 - 1)^2}{2k^2}\right) + O(\varepsilon_j^3).
\end{aligned}$$
On the other hand, Lemma 1(3) gives $L(\partial\Omega_j) - 2|\Omega_j| = 2\pi\!\left(c + \frac{k^2 - 1}{2}\right)\varepsilon_j^2 + O(\varepsilon_j^4)$. Equating the two expressions and dividing by $\pi\varepsilon_j^2$ gives
$$\alpha_j^2 + \frac{(k^2 - 1)^2}{2k^2} = 2c + (k^2 - 1) + O(\varepsilon_j),$$
and therefore
$$\alpha_j^2 = 2c + (k^2 - 1) - \frac{(k^2 - 1)^2}{2k^2} + O(\varepsilon_j) = 2c + \frac{k^4 - 1}{2k^2} + O(\varepsilon_j). \tag{3.7}$$

Finally, evaluate the graphical sign condition (3.1) at $\phi = \pi/k$, where $\cos(k\phi) = -1$. Substituting into (3.6) yields
$$0 \ge \frac{1}{\varepsilon_j}\partial_t\eta_j\!\left(0, \frac{\pi}{k}\right) = -\alpha_j + \frac{k^2 - 1}{k} + O(\varepsilon_j),$$
so $\alpha_j \ge \frac{k^2 - 1}{k} - O(\varepsilon_j)$, and squaring gives
$$\alpha_j^2 \ge \frac{(k^2 - 1)^2}{k^2} - O(\varepsilon_j). \tag{3.8}$$
Combining (3.7) and (3.8) yields
$$2c + \frac{k^4 - 1}{2k^2} \ge \frac{(k^2 - 1)^2}{k^2} - O(\varepsilon_j).$$
Letting $j \to \infty$, we obtain
$$2c \ge \frac{2(k^2 - 1)^2 - (k^4 - 1)}{2k^2} = \frac{k^4 - 4k^2 + 3}{2k^2} = \frac{(k^2 - 1)(k^2 - 3)}{2k^2},$$
i.e., $c \ge c_{\max}(k) = \frac{(k^2 - 1)(k^2 - 3)}{4k^2}$, contradicting our hypothesis $0 < c < c_{\max}(k)$.

This contradiction proves that no classical solution $u \in C^2(\Omega_{k,c,\varepsilon}) \cap C^0(\overline{\Omega_{k,c,\varepsilon}})$ exists for sufficiently small $\varepsilon > 0$, completing the proof of Theorem 1. $\blacksquare$

---

## 4. Separation of Prior Work vs. New Contribution

- **Known prior work (explicitly credited):**
  - Serrin (1969), *The problem of Dirichlet for quasilinear elliptic equations with many independent variables*, Phil. Trans. Roy. Soc. A 264: curvature condition $\kappa > 2|H|$ for arbitrary continuous boundary data $\varphi$.
  - Allard (1972, 1975), *On the first variation of a varifold* (Ann. of Math. 95) and *boundary behavior* (Ann. of Math. 101): interior and boundary $C^{1,\alpha}$ regularity for varifolds with bounded mean curvature and smooth boundaries at density $\frac{1}{2}$.
  - Giusti (1978), *On the equation of surfaces of prescribed mean curvature*, Invent. Math. 46: generalized BV minimizers under the Cheeger inequality $2|H| < h(\Omega)$.
  - López–Montiel (1995, 1996), López (1999, 2001, 2002, 2019), Ripoll (2001, 2002): existence of CMC graphs with $\varphi = 0$ on bounded convex domains under $2|\Omega|H^2 < \pi$, $LH^2 < \sqrt{3}\pi$ (as stated in `arXiv:2505.01143v1`), $\mathrm{diam}(\Omega) < 1/|H|$, strip conditions, or $\kappa > |H|$; height estimates and flux formula.
  - López (May 2025, `arXiv:2505.01143v1`): formulated Problem 4.1 (`[4*]`) asking to solve (4.1) for $\varphi = 0$ on bounded convex domains under $|\Omega|H^2 < \pi$, $LH^2 < 2\pi$, and $\mathrm{diam}(\Omega) < 2/|H|$.
- **New contribution (this work):**
  - Simultaneous disproof of **all three parts** of Problem 4.1 via the explicit real-analytic constant-width family $h_\varepsilon(\theta) = 1 - c\varepsilon^2 + \varepsilon\cos(k\theta)$ ($k \ge 3$ odd, $0 < c < \frac{(k^2-1)(k^2-3)}{4k^2}$).
  - Identification of the exact closed-form homogeneous Jacobi modes $f_k(t) = \frac{k+t}{k}\left(\frac{1-t}{1+t}\right)^{k/2}$ on $S^2_-$ and exact asymptotic threshold $c_{\max}(k) = \frac{(k^2-1)(k^2-3)}{4k^2}$ separating graphical existence from boundary detachment/overhang.
  - Self-contained non-existence proof combining the Serrin–Rosenberg superharmonic height bound, $B_1$ calibration, boundary first-variation verification without a priori $C^1(\overline{\Omega})$ regularity, Allard boundary regularity, orthogonal Schauder $O(\varepsilon)$ estimates, and the exact conormal flux formula.
  - Independent pure-stdlib nonlinear 2D spectral CMC solver (`verify.py`) confirming both sides of the $c = \frac{4}{3}$ phase transition ($k=3$, $c = \frac{1}{2}$ overhanging with $\partial_t\eta(0,\pi/3)/\varepsilon \to +\frac{1}{3}$ vs. $c = 2$ graphical with $\partial_t\eta(0,\pi/3)/\varepsilon \to \frac{8-\sqrt{76}}{3} < 0$) to $< 10^{-9}$ PDE residual for $k = 3$ (and $\approx 10^{-6}$ for $k = 5$).

---

## 5. 7-Layer Prior-Art Clearance Audit

| Layer | Check Performed | Outcome |
|---|---|---|
| **1. Local Git Branches** | Inspected all local & remote branches in `C:\Users\s6lem\.t3\projects\conjectures` and `D:\conjectures_tmp\unsolved-science-fork`. | **CLEAR** — zero branches touching `ARXM-30197`, `2505.01143`, or López CMC problems. |
| **2. GitHub PRs (`Okidoki9903/unsolved-science`)** | Queried `gh api search/issues?q=repo:Okidoki9903/unsolved-science+is:pr+ARXM-30197` and `+2505.01143` across all open and closed PRs. | **CLEAR** — only `spec_audit` PRs (`#1713` open, `#3100` closed); zero solution/reduction PRs. |
| **3. Verbatim Primary Source** | Downloaded arXiv TeX source `2505.01143v1` (`open-problems-cmc-finalversion.tex`) and verified exact wording, numbering (`Problem 4.1`, `[4*]`, `\label{p41}`), and equation (4.1). | **VERIFIED** — verbatim text quoted in Section 1; dimensional typo `LH^2` vs `L|H|` noted and both resolved. |
| **4. Literature Search (2000–2026)** | Searched arXiv API (all 2025–2026 CMC/Dirichlet/convex papers) and web search for `"2505.01143"`, `"constant width" "constant mean curvature" "Dirichlet"`, `"hemisphere" "overhang" "Dirichlet" "convex"`, Giusti/López/Ripoll/Finn literature. | **CLEAR** — three 2026 preprints citing `2505.01143` (`arXiv:2609.24766`, `2609.28929`, `2609.39790`) address circular-boundary/spherical-cap problems rather than Problem 4.1; no prior resolution of Problem 4.1 was found. |
| **5. Mandatory DataCite Zenodo Check** | Queried `api.datacite.org/dois?prefix=10.5281&query=...` for `ARXM-30197` (0 hits), `2505.01143` (0 hits), `Rafael Lopez constant mean curvature` (0 hits), `Dirichlet problem constant mean curvature convex` (11 hits — inspected titles: unrelated Yang–Mills / Clay / quantum gravity items), `constant width mean curvature Dirichlet` (53 hits — inspected titles: unrelated), `compact constant mean curvature surfaces with boundary` (95 hits — inspected titles: unrelated CFD/materials items). | **CLEAR** — zero Zenodo preprints resolving `ARXM-30197` or Problem 4.1. |
| **6. Credit & Separation** | Explicitly separated classical ingredients (Serrin, Allard, Giusti, López–Montiel) from our new counterexample family, exact Jacobi modes, sharp threshold $c_{\max}(k)$, and proof. | **VERIFIED** — documented in Section 4. |
| **7. Ruthless Self-Audit** | Audited every step: (i) verified no a priori $C^1(\overline{\Omega})$ assumption is hidden in Lemma 2, Lemma 3, or Lemma 4; (ii) verified exact sign of $\partial_t\eta(0,\phi) \le 0$ for graphicality; (iii) verified exact sign and factor of 2 in the conormal flux formula (3.5) both analytically and against exact shifted spheres and the 2nd-order Lyapunov–Schmidt integral; (iv) verified exact strict convexity, constant width, perimeter, and area; (v) solved the full nonlinear 2D CMC PDE numerically across $c = \frac{4}{3}$ in `verify.py`. | **PASSED** — independently cross-checked; `python -O -W error verify.py` prints `ALL CHECKS PASSED`. |

---

## 6. Computational Verification Summary (`verify.py`)

Running `python -O -W error verify.py` executes six independent verification modules using 100% Python standard library (`math`, `fractions`) with zero `assert` statements:
1. **Exact rational arithmetic** (`fractions.Fraction`): verifies $c_{\max}(k) = \frac{(k^2-1)(k^2-3)}{4k^2}$ for $k \in \{3, 5, 7, 9, 11, 13\}$, the rational witness $(k=3, c=\frac{1}{2}, \alpha = \frac{7}{3}, \text{overhang margin } +\frac{1}{3})$, and the even-mode threshold $c_*(2) = \frac{19}{16}$.
2. **Exact constant-width domain geometry**: verifies strict convexity, brute-force diameter $= 2(1 - c\varepsilon^2) < 2$, Simpson perimeter $= 2\pi(1 - c\varepsilon^2) < 2\pi$ to $< 10^{-12}$, Green's-theorem area $= \pi((1-c\varepsilon^2)^2 - \frac{k^2-1}{2}\varepsilon^2) < \pi$ to $< 10^{-12}$, and Newton-inverted polar expansion $r_\varepsilon(\phi) = 1 + \varepsilon\cos(k\phi) + O(\varepsilon^2)$.
3. **Exact analytic Jacobi ODE**: verifies $((1-t^2)f_k')' + (2 - \frac{k^2}{1-t^2})f_k = 0$ to $< 10^{-11}$, $f_k(0) = 1$, $f_k'(0) = -\frac{k^2-1}{k}$ for $k \in \{1, 2, 3, 4, 5, 7\}$.
4. **Exact 3D mean curvature & 2nd-order Lyapunov–Schmidt check**: verifies $\mathcal{H} \equiv 1$ on $S^2_-$ and shifted spheres ($< 10^{-13}$), exact conormal flux formula ($< 10^{-15}$), vanishing $O(\varepsilon)$ residual ($< 10^{-9}$), and the exact quadratic bifurcation integral $2\int_{S^2_-} t H_2(\eta_1)\,dA = -\pi(\alpha^2 + \frac{1}{2k^2})$ to $< 10^{-5}$.
5. **Hemisphere calibration**: verifies $\mathcal{J}_{B_1}(u_0) = \frac{2\pi}{3}$, $\mathrm{Area}(S^2_-) = 2\pi$, $w_0 \equiv 0$, and strict calibration gap on non-spherical competitors.
6. **Direct nonlinear 2D spectral CMC solver on $\overline{S^2_-}$**: solves $\mathcal{H}(\eta) = 1$ with exact boundary $\eta(0, \phi) = r_\varepsilon(\phi) - 1$ to residual $< 10^{-9}$ for $k = 3$ ($\approx 10^{-6}$ for $k = 5$) and flux error $< 10^{-12}$, confirming strict overhang at $k = 3, c = \frac{1}{2}$ ($\partial_t\eta(0,\pi/3)/\varepsilon \to +0.333226$ vs. exact $+\frac{1}{3}$), graphicality at $k = 3, c = 2$ ($\to -0.239378$ vs. exact $-0.239266$), and strict overhang at $k = 5, c = 2$ ($\to +0.740429$ vs. exact $+0.740443$).

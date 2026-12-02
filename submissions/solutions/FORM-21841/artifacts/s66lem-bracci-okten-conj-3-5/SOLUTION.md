# Disproof of Conjecture 3.5 (with and without Boundary Analytic Discs) and Analysis of Conjecture 3.11 of Bracci–Ökten (2025) (`FORM-21841`)

- **Catalog ID:** `FORM-21841` (umbrella entry for Bracci–Ökten 2025; note that PR `#1858` proposes Question 3.10 as the canonical item, which this submission does not resolve—this submission specifically addresses **Conjecture 3.5** and **Conjecture 3.11**)
- **Primary Source:** Filippo Bracci and Ahmed Yekta Ökten, *Some open questions and conjectures about visibility and iteration in bounded convex domains in $\mathbb{C}^N$*, Complex Analysis and its Synergies **11**, 23 (2025), DOI: `10.1007/s40627-025-00172-2`, arXiv: `2507.19967`, zbMATH: `Zbl 1573.30024`.
- **Verification Script:** [verify.py](verify.py) (100% Python standard library, zero `assert` statements, passes `python -O -W error verify.py`).

---

## 1. Verbatim Primary-Source Problem Statements

All definitions and conjecture statements below are verified directly from the authors' arXiv TeX source (`arXiv:2507.19967`, file `problems-convex-domains-final-revised.tex`).

### Conventions and Definitions (Sections 2–3 of Bracci–Ökten)

For a bounded convex domain $\Omega \subset \mathbb{C}^N$, let $k_\Omega$ denote its Kobayashi distance and $\kappa_\Omega$ its Kobayashi–Royden infinitesimal metric; throughout this note we adopt the standard normalization on the unit disc $\mathbb{D} = \{ \zeta \in \mathbb{C} : |\zeta| < 1 \}$ (the source paper does not fix an explicit factor of $2$):
$$\kappa_\mathbb{D}(\zeta; v) = \frac{|v|}{1 - |\zeta|^2}, \qquad k_\mathbb{D}(z, w) = \mathrm{arctanh}\left|\frac{z - w}{1 - \bar{z} w}\right| = \frac{1}{2}\log\frac{|1 - \bar{z} w| + |z - w|}{|1 - \bar{z} w| - |z - w|}.$$
A *geodesic segment* $\gamma : [0, 1] \to \Omega$ is an absolutely continuous curve such that for all $0 \le s \le t \le 1$,
$$\int_s^t \kappa_\Omega(\gamma(r); \gamma'(r))\, dr = k_\Omega(\gamma(s), \gamma(t)).$$
A *complex geodesic* is a holomorphic isometry $\varphi : (\mathbb{D}, k_\mathbb{D}) \to (\Omega, k_\Omega)$. By Lempert's theorem, every pair of points in a bounded convex domain lies in the image of a complex geodesic, and every complex geodesic $\varphi : \mathbb{D} \to \Omega$ admits a holomorphic left-inverse $\rho : \Omega \to \mathbb{D}$ with $\rho \circ \varphi = \mathrm{id}_\mathbb{D}$.

**Definition 3.1 (Bracci–Ökten, excerpted):**
> Let $\Omega \subset \mathbb{C}^N$ be a bounded convex domain. Let $p, q \in \partial \Omega$, $p \neq q$. We say that $p$ and $q$ are *essentially visible* if there exists a compact set $K \subset\subset \Omega$ such that for every sequences $\{z_k\}, \{w_k\} \subset \Omega$ so that $\{z_k\}$ converges to $p$ and $\{w_k\}$ converges to $q$ there exists a sequence of geodesic segments $\{\gamma_k\}$ such that $\gamma_k(0) = z_k$, $\gamma_k(1) = w_k$ and $\gamma_k(s_k) \in K$ for some $s_k \in (0, 1)$ and for all $k$.
> We say that $p$ and $q$ are *strongly visible* if there exists a compact set $K \subset\subset \Omega$ so that for every sequence of geodesic segments $\{\gamma_k\}$ such that $\{\gamma_k(0)\}$ converges to $p$ and $\{\gamma_k(1)\}$ converges to $q$ there is $s_k \in (0, 1)$ such that $\gamma_k(s_k) \in K$ for all $k$ sufficiently large.
> We say that $q$ is *non-visible* with respect to $p$ (or, equivalently, $p$ is *non-visible* with respect to $q$) if $p$ and $q$ are not essentially visible.
> If every $p, q \in \partial\Omega$, $p \neq q$ are strongly visible, we say that $\Omega$ is *visible*.

**Definition 3.4 (Bracci–Ökten, verbatim):**
> Let $\Omega \subset \mathbb{C}^N$ be a bounded convex domain. Let $\{\gamma_k\}$ be a sequence of geodesic segments. We say that $\{\gamma_k\}$ is a sequence of *non-visible geodesic segments* if
> 1. for every compact set $K \subset\subset \Omega$ there exists $k_0$ such that $\gamma_k([0, 1]) \cap K = \emptyset$ for all $k \ge k_0$,
> 2. there exist $p, q \in \partial\Omega$, $p \neq q$ such that $\lim_{k \to \infty} \gamma_k(0) = p$ and $\lim_{k \to \infty} \gamma_k(1) = q$.

### Target 1: Conjecture 3.5 (Bracci–Ökten, verbatim)

> **Conjecture 3.5.** Let $\Omega \subset \mathbb{C}^N$ be a bounded convex domain. Let $\{\gamma_k\}$ be a sequence of non-visible geodesic segments and let
> $$\Gamma(\{\gamma_k\}) := \{ p \in \partial\Omega : \exists \{t_{k_n}\} \subset [0, 1] : \lim_{n \to \infty} \gamma_{k_n}(t_{k_n}) = p \}.$$
> If $p, q \in \Gamma(\{\gamma_k\})$ and $p \neq q$ then
> - either $\{ t p + (1 - t) q, \, 0 < t < 1 \} \subset \Omega$,
> - or, $\{ t p + (1 - t) q, \, 0 \le t \le 1 \} \subset \partial\Omega$ and $(\mathbb{C}(p - q) + q) \cap \Omega = \emptyset$.

### Target 2: Conjecture 3.11 (Bracci–Ökten, verbatim)

For $z_0 \in \Omega$, let $\mathcal{G}_{z_0}$ be the family of all geodesic segments $\gamma : [0, R] \to \Omega$ ($R > 0$) and geodesic rays $\gamma : [0, +\infty) \to \Omega$ starting from $\gamma(0) = z_0$, parameterized in hyperbolic arc-length ($\kappa_\Omega(\gamma(s); \gamma'(s)) = 1$ for almost all $s$).

> **Conjecture 3.11.** Let $\Omega \subset \mathbb{C}^N$ be a bounded convex domain. Then $\Omega$ is visible if and only if $\mathcal{G}_{z_0}$ is uniformly equicontinuous (as family of functions from $[0, +\infty)$ endowed with the Euclidean topology to $\mathbb{C}^N$ endowed with the Euclidean topology).

---

## 2. Seven-Layer Prior-Art Clearance

1. **Local git branches & solutions directory:** Checked `D:\conjectures_tmp\unsolved-science-fork` (`submissions/solutions/` and `git branch -a`) and `C:\Users\s6lem\.t3\projects\conjectures` (`git branch -a`). `FORM-21841` has no local solution directory and no branch.
2. **Targeted GitHub PR search:** `FORM-21841` is an umbrella entry (`statement_status: missing`). Two open PRs touch `FORM-21841`—PR `#1858` (a `spec_audit` by `davegoldblatt` proposing Question 3.10 as the canonical item) and PR `#3514` (a `spec_audit` by `jakeybakeypants`). Zero solution PRs exist, and neither touches Conjecture 3.5 or Conjecture 3.11. Note explicitly that this submission resolves Conjecture 3.5 (and analyzes Conjecture 3.11) and does **not** resolve Question 3.10.
3. **Primary source verification:** Downloaded `arXiv:2507.19967` TeX source directly and verified verbatim statements, definitions, and theorem numbering (`3.5` and `3.11`).
4. **Literature search (arXiv, zbMATH, web):** Verified `Zbl 1573.30024` and recent 2025–2026 visibility literature, including:
   - A. Y. Ökten, *On non-visibility of Kobayashi geodesics and the geometry of the boundary*, J. Geom. Anal. **34**, 371 (2024) — establishes Conjecture 3.5 under $\mathcal{C}^{1+\varepsilon}$-smoothness of $\partial\Omega$ (using A. Zimmer, Adv. Math. **308** (2017)).
   - F. Bracci and A. Y. Ökten, *On the failure of the Denjoy–Wolff Theorem in convex domains*, Proc. Amer. Math. Soc. **154** (2026), 3303–3317 — constructs smooth convex domains without boundary analytic discs where the Denjoy–Wolff property fails.
   - N. Nikolov and A. D. Sarkar, *Kobayashi visibility of strictly convex domains*, arXiv:2610.12502 (Oct 2026) — proves every bounded strictly convex domain in $\mathbb{C}^N$ is visible.
   - N. Rawat and A. D. Sarkar, *An intrinsic notion of visibility and classification of planar Denjoy–Wolff domains*, arXiv:2610.25815 (Oct 2026).
   None of these papers resolves Conjecture 3.5 (without $\mathcal{C}^{1+\varepsilon}$-smoothness) or Conjecture 3.11.
5. **DataCite Zenodo check:** Queried `https://api.datacite.org/dois?prefix=10.5281` for `Bracci Okten visibility`, `2507.19967`, `Denjoy-Wolff visibility convex`, and `complex visible convex domain`: `0` relevant Zenodo deposits.
6. **Separation of prior results vs. new contributions:**
   - **Classical / prior results used:** Lempert's theory of complex geodesics in bounded convex domains; product formula for $k_{D_1 \times D_2}$ and $\kappa_{D_1 \times D_2}$ (Jarnicki–Pflug, Thm. 3.1.9 & Prop. 3.5.10); holomorphic contractivity of $k_\Omega$ and $\kappa_\Omega$; Schwarz–Pick lemma; Fatou's theorem and Poisson representation on $\mathbb{D}$; Baire Category Theorem; Ökten (2024) for the positive $\mathcal{C}^{1+\varepsilon}$ case of Conjecture 3.5; Bracci (2024, Lemma 3.1) for the forward implication of compactified Conjecture 3.11.
   - **New results proved here:**
     - **Theorem A (Explicit Elementary Disproof of Conjecture 3.5 on $D \times \mathbb{D}$):** Constructs two explicit families of real-analytic non-visible geodesic segments (lying in explicit complex geodesics) on the bounded convex domain $D \times \mathbb{D} \subset \mathbb{C}^2$ (where $D$ is the open right half-disc), refuting Conjecture 3.5 both with **unique** geodesic segments between **non-essentially-visible** endpoints (Part (i)) and with entire complex geodesics escaping all compacta (Part (ii)).
     - **Theorem B (Strong Disproof of Conjecture 3.5 with No Non-Trivial Analytic Discs in $\partial\Omega$):** Constructs an explicit bounded convex domain $\Omega = \Omega_1 \cap \Omega_2 \cap B \subset \mathbb{C}^2$ whose boundary contains **no non-trivial analytic discs**, together with non-essentially-visible endpoints $p, q \in \partial\Omega$ for which **every** sequence of geodesic segments joining $z_k \to p$ to $w_k \to q$ is non-visible yet satisfies $[p, q] \subset \partial\Omega$ and $(\mathbb{C}(p - q) + q) \cap \Omega \neq \emptyset$. Thus Conjecture 3.5 fails even after excluding boundary analytic discs and restricting to non-essentially-visible endpoints. (Note that in both Theorem A and Theorem B, $\partial\Omega$ is smooth/flat near $p$, while the corner lies at $q \in \Sigma_1 \cap \Sigma_2$; thus Ökten's $\mathcal{C}^{1+\varepsilon}$ theorem requires boundary regularity away from the starting endpoint as well, while $\mathcal{C}^1$ or Dini regularity remains open.)
     - **Theorem C (Remark on the Topology in Conjecture 3.11 and Analysis of the Compactified Formulation):** Notes that for *every* bounded domain $\Omega \subset \mathbb{C}^N$ (visible or not), $\mathcal{G}_{z_0}$ is uniformly $\mathrm{diam}(\Omega)$-Lipschitz on $([0, +\infty), |\cdot|)$, showing that the literal wording ("Euclidean topology" on $[0, +\infty)$) in Conjecture 3.11 is a misstated topology / misprint. Formulates the intended compactified uniform structure $d_{\tanh}(s, t) = |\tanh s - \tanh t|$, proves its exact equivalence to the uniform Cauchy condition $(\mathrm{UC}_\infty)$ at $+\infty$, gives a self-contained proof that visibility implies $(\mathrm{UC}_\infty)$, and proves that $(\mathrm{UC}_\infty)$ fails on an explicit $\mathcal{C}^\infty$-smooth bounded convex non-visible domain $\Omega_{\mathrm{sm}} \subset \mathbb{C}^2$ with no boundary analytic discs.
7. **Adversarial self-audit:** Every constant, sign, radius bound, convexity/subharmonicity check, smoothness bound at segment endpoints, and asymptotic gap was audited line-by-line and independently checked in [verify.py](verify.py).

---

## 3. Theorem A: Explicit Disproof of Conjecture 3.5 on $D \times \mathbb{D}$

Let $D := \{ z \in \mathbb{C} : |z| < 1, \; \mathrm{Re}\, z > 0 \}$ be the open right half-disc, and let
$$\Omega := D \times \mathbb{D} \subset \mathbb{C}^2.$$
Clearly $\Omega$ is a bounded convex domain in $\mathbb{C}^2$.

### Lemma 3.1 (Explicit Biholomorphism $\Phi : D \to \mathbb{D}$)
Define $\Phi : D \to \mathbb{D}$ by composing:
$$w_1(z) := \frac{1 + i z}{1 - i z}, \qquad w_2(z) := w_1(z)^2, \qquad u(z) := \frac{w_2(z) - \frac{1}{9}}{9 - w_2(z)}, \qquad \Phi(z) := \frac{u(z) - i}{u(z) + i}.$$
Then $\Phi : D \to \mathbb{D}$ is a biholomorphism that extends to a homeomorphism $\overline{D} \to \overline{\mathbb{D}}$ satisfying $\Phi(i/2) = -1$ and $\Phi(-i/2) = +1$. Its inverse $\psi = \Phi^{-1} : \mathbb{D} \to D$ is given explicitly by
$$u(\zeta) = i \frac{1 + \zeta}{1 - \zeta}, \qquad w_2(\zeta) = \frac{9 u(\zeta) + \frac{1}{9}}{u(\zeta) + 1}, \qquad w_1(\zeta) = \sqrt{w_2(\zeta)}, \qquad \psi(\zeta) = -i \frac{w_1(\zeta) - 1}{w_1(\zeta) + 1},$$
where $\sqrt{\cdot}$ denotes the principal square root mapping the open upper half-plane $\mathbb{H} = \{ \mathrm{Im}\, w > 0 \}$ onto the open first quadrant $Q_1 = \{ \mathrm{Re}\, w > 0, \; \mathrm{Im}\, w > 0 \}$.

*Proof.* The Möbius transformation $w_1(z) = (1 + i z)/(1 - i z)$ maps the vertical diameter $\{ i y : y \in (-1, 1) \}$ onto $(0, +\infty)$ (with $w_1(i/2) = 1/3$, $w_1(0) = 1$, $w_1(-i/2) = 3$) and maps the open semicircle $\{ e^{i\theta} : \theta \in (-\pi/2, \pi/2) \}$ onto $i(0, +\infty)$, since
$$w_1(e^{i\theta}) = \frac{1 - \sin\theta + i\cos\theta}{1 + \sin\theta - i\cos\theta} = \frac{i\cos\theta}{1 + \sin\theta}.$$
Since $w_1(1/2) = (3 + 4i)/5 \in Q_1$, $w_1$ maps $D$ biholomorphically onto $Q_1$. Next, $w_2 = w_1^2$ maps $Q_1$ biholomorphically onto $\mathbb{H}$, taking $1/3 \mapsto 1/9$ and $3 \mapsto 9$. For $w_2 = x + i y \in \mathbb{H}$,
$$\mathrm{Im}\left(\frac{w_2 - \frac{1}{9}}{9 - w_2}\right) = \frac{\frac{80}{9} y}{|9 - w_2|^2} > 0,$$
so $u$ is an automorphism of $\mathbb{H}$ sending $1/9 \mapsto 0$ and $9 \mapsto \infty$. Finally, $u \mapsto (u - i)/(u + i)$ maps $\mathbb{H}$ biholomorphically onto $\mathbb{D}$ sending $0 \mapsto -1$ and $\infty \mapsto +1$. Since $\partial D$ is a Jordan curve, $\Phi$ extends to a homeomorphism $\overline{D} \to \overline{\mathbb{D}}$ with $\Phi(i/2) = -1$ and $\Phi(-i/2) = +1$, and inverting each step yields the stated formula for $\psi$. $\square$

### Theorem A (Disproof of Conjecture 3.5 on $D \times \mathbb{D}$)
Let $\Omega = D \times \mathbb{D} \subset \mathbb{C}^2$.
1. **(Non-essentially-visible endpoints and unique geodesic segments):** Set $p = (i/2, 0)$ and $q = (-i/2, 1)$ in $\partial\Omega$. For each integer $k \ge 3$, define
   $$z_k := \left(\frac{1}{k} + \frac{i}{2}, \, 0\right) \in \Omega, \qquad L_k := k_D\left(\frac{1}{k} + \frac{i}{2}, \, \frac{1}{k} - \frac{i}{2}\right), \qquad r_k := \tanh(L_k), \qquad w_k := \left(\frac{1}{k} - \frac{i}{2}, \, r_k\right) \in \Omega.$$
   Then $z_k \to p$, $w_k \to q$, and for each $k \ge 3$ there is a **unique** unit-speed geodesic segment $\gamma_k : [0, L_k] \to \Omega$ joining $z_k$ to $w_k$ (equivalently, every geodesic segment $[0, 1] \to \Omega$ joining $z_k$ to $w_k$ has the same image $\gamma_k([0, L_k])$). Moreover, $\gamma_k$ is real-analytic and lies in a complex geodesic of $\Omega$, and $\{\tilde{\gamma}_k(t) := \gamma_k(t L_k)\}_{k \ge 3}$ is a sequence of non-visible geodesic segments (in particular, $p$ and $q$ are **not essentially visible**). Yet $p, q \in \Gamma(\{\tilde{\gamma}_k\})$ satisfy:
   - $\{ t p + (1 - t) q : 0 \le t \le 1 \} \subset \partial\Omega$ (so $\{ t p + (1 - t) q : 0 < t < 1 \} \not\subset \Omega$), and
   - $(\mathbb{C}(p - q) + q) \cap \Omega \neq \emptyset$, explicitly containing $\left(\frac{1}{2} + \frac{i}{2}, \frac{i}{2}\right) \in \Omega$.
2. **(Entire complex geodesics escaping all compacta):** Set $p' = (i/2, 0)$ and $q' = (-i/2, 0)$ in $\partial\Omega$. With $\psi : \mathbb{D} \to D$ from Lemma 3.1 and $r_k := 1 - 1/k$ ($k \ge 2$), the maps
   $$\varphi_k(\zeta) := \left(\psi(\zeta), \, \frac{\zeta^2 - r_k^2}{1 - r_k^2 \zeta^2}\right), \qquad \zeta \in \mathbb{D},$$
   are complex geodesics of $\Omega$ whose **entire images** $\varphi_k(\mathbb{D})$ escape every compact $K \subset\subset \Omega$. Setting $\gamma_k^*(t) := \varphi_k((2t - 1) r_k)$ for $t \in [0, 1]$ yields a sequence of real-analytic non-visible geodesic segments with $p', q' \in \Gamma(\{\gamma_k^*\})$ such that $[p', q'] \subset \partial\Omega$ while $(\mathbb{C}(p' - q') + q') \cap \Omega = D \times \{0\} \neq \emptyset$.

*Proof.* Recall the product formulas for the Kobayashi distance and Kobayashi–Royden metric on $\Omega = D \times \mathbb{D}$:
$$k_\Omega((z_1, z_2), (w_1, w_2)) = \max\{ k_D(z_1, w_1), \, k_\mathbb{D}(z_2, w_2) \},$$
$$\kappa_\Omega((z_1, z_2); (v_1, v_2)) = \max\{ \kappa_D(z_1; v_1), \, \kappa_\mathbb{D}(z_2; v_2) \}.$$

**Proof of (1):** For $k \ge 3$, $|\frac{1}{k} \pm \frac{i}{2}| = \sqrt{k^{-2} + \frac{1}{4}} < 1$ and $\mathrm{Re}(\frac{1}{k} \pm \frac{i}{2}) = \frac{1}{k} > 0$, so $z_k, w_k \in \Omega$. As $k \to \infty$, $\Phi(\frac{1}{k} + \frac{i}{2}) \to -1$ and $\Phi(\frac{1}{k} - \frac{i}{2}) \to +1$, hence $L_k = k_\mathbb{D}(\Phi(\frac{1}{k} + \frac{i}{2}), \Phi(\frac{1}{k} - \frac{i}{2})) \to +\infty$, so $r_k = \tanh(L_k) \to 1^-$ and $w_k \to q = (-i/2, 1)$.

By construction, $k_\mathbb{D}(0, r_k) = L_k = k_D(z_{k,1}, w_{k,1})$, so $k_\Omega(z_k, w_k) = L_k$. Let $\gamma_k(s) = (\alpha_k(s), \beta_k(s))$ ($s \in [0, L_k]$) be any unit-speed geodesic segment from $z_k$ to $w_k$ (so $\kappa_\Omega(\gamma_k(s); \gamma_k'(s)) = 1$ a.e. on $[0, L_k]$). Then $\kappa_D(\alpha_k(s); \alpha_k'(s)) \le 1$ a.e., while
$$L_k = k_D(z_{k,1}, w_{k,1}) \le \int_0^{L_k} \kappa_D(\alpha_k(s); \alpha_k'(s))\, ds \le L_k.$$
Hence $\kappa_D(\alpha_k(s); \alpha_k'(s)) = 1$ a.e. and $\alpha_k$ is a unit-speed geodesic in $(D, k_D)$ from $z_{k,1}$ to $w_{k,1}$. Since $\Phi : (D, k_D) \to (\mathbb{D}, k_\mathbb{D})$ is an isometry and unit-speed geodesics in the Poincaré disc $(\mathbb{D}, k_\mathbb{D})$ are unique, $\alpha_k$ is uniquely determined: explicitly, if $m_k \in \mathrm{Aut}(\mathbb{D})$ is the unique automorphism sending $0 \mapsto \Phi(z_{k,1})$ and $r_k \mapsto \Phi(w_{k,1})$, then $\alpha_k(s) = \psi(m_k(\tanh s))$. By the identical argument on the second factor, $\beta_k$ is the unique unit-speed geodesic in $\mathbb{D}$ from $0$ to $r_k$, namely $\beta_k(s) = \tanh s$. Conversely, $\varphi_k(\zeta) := (\psi(m_k(\zeta)), \zeta)$ is a complex geodesic of $\Omega$ (with holomorphic left-inverse $\pi_2(z, w) = w$), and $\gamma_k(s) = \varphi_k(\tanh s)$ is its real-analytic restriction to $[0, r_k]$. Since any geodesic segment $\sigma : [0, 1] \to \Omega$ from $z_k$ to $w_k$ is a monotone reparametrization of its unit-speed parametrization $\gamma_k$, every geodesic segment from $z_k$ to $w_k$ has the exact same image $\gamma_k([0, L_k])$.

To verify escape from compacta, let $K \subset\subset \Omega$ be compact. Then $K \subseteq K_1 \times K_2$ with $K_1 = \pi_1(K) \subset\subset D$ and $K_2 = \pi_2(K) \subset\subset \mathbb{D}$ compact. Set $M := \max_{w \in K_2} k_\mathbb{D}(0, w) < \infty$. Because $z_{k,1} \to i/2 \in \partial D$ and $(D, k_D)$ is complete, there exists $k_0 \ge 3$ such that $k_D(z_{k,1}, K_1) > M$ for all $k \ge k_0$. For any $k \ge k_0$ and any $s \in [0, L_k]$: if $\beta_k(s) = \tanh s \in K_2$, then $s = k_\mathbb{D}(0, \tanh s) \le M$, whence
$$k_D(z_{k,1}, \alpha_k(s)) = s \le M < k_D(z_{k,1}, K_1),$$
so $\alpha_k(s) \notin K_1$. Therefore $\gamma_k([0, L_k]) \cap (K_1 \times K_2) = \emptyset$ for all $k \ge k_0$. Since the image $\gamma_k([0, L_k])$ is unique, $p$ and $q$ are not even essentially visible.

Finally, $p = \lim \tilde{\gamma}_k(0)$ and $q = \lim \tilde{\gamma}_k(1)$ both lie in $\Gamma(\{\tilde{\gamma}_k\})$ with $p \neq q$. For every $t \in [0, 1]$,
$$t p + (1 - t) q = \left(\left(t - \frac{1}{2}\right) i, \, 1 - t\right) \in \partial D \times \overline{\mathbb{D}} \subset \partial\Omega,$$
because $\mathrm{Re}((t - 1/2) i) = 0$, $|(t - 1/2) i| \le 1/2 < 1$, and $|1 - t| \le 1$. Thus the open segment $(p, q)$ is disjoint from $\Omega$. On the other hand, $p - q = (i, -1)$, and setting $\lambda = 1 - i/2 \in \mathbb{C}$ yields
$$q + \lambda(p - q) = \left(-\frac{i}{2} + \left(1 - \frac{i}{2}\right)i, \, 1 - \left(1 - \frac{i}{2}\right)\right) = \left(\frac{1}{2} + \frac{i}{2}, \, \frac{i}{2}\right) \in D \times \mathbb{D} = \Omega,$$
since $\mathrm{Re}(1/2 + i/2) = 1/2 > 0$, $|1/2 + i/2| = 1/\sqrt{2} < 1$, and $|i/2| = 1/2 < 1$. Hence $(\mathbb{C}(p - q) + q) \cap \Omega \neq \emptyset$, contradicting both alternatives of Conjecture 3.5.

**Proof of (2):** For $k \ge 2$, the Blaschke product
$$B_k(\zeta) := \frac{\zeta - r_k}{1 - r_k \zeta} \cdot \frac{\zeta + r_k}{1 + r_k \zeta} = \frac{\zeta^2 - r_k^2}{1 - r_k^2 \zeta^2}$$
maps $\mathbb{D}$ holomorphically into $\mathbb{D}$ with $B_k(\pm r_k) = 0$. Hence $\varphi_k(\zeta) = (\psi(\zeta), B_k(\zeta))$ maps $\mathbb{D}$ into $D \times \mathbb{D}$ and admits the holomorphic left-inverse $\rho(z, w) := \Phi(z)$, so $\varphi_k$ is a complex geodesic of $\Omega$. Given any compact $K \subseteq K_1 \times K_2 \subset\subset D \times \mathbb{D}$, pick $R \in (0, 1)$ such that $\Phi(K_1) \subseteq \overline{D(0, R)}$ and $K_2 \subseteq \overline{D(0, R)}$. For all $|\zeta| \le R$,
$$|B_k(\zeta) + 1| = \left|\frac{(1 - r_k^2)(1 + \zeta^2)}{1 - r_k^2 \zeta^2}\right| \le \frac{2(1 - r_k^2)}{1 - R^2}.$$
Choose $k_0$ so that $2(1 - r_k^2)/(1 - R^2) < 1 - R$ for all $k \ge k_0$. Then for every $k \ge k_0$ and every $\zeta \in \mathbb{D}$, either $|\zeta| > R$ (so $\psi(\zeta) \notin K_1$) or $|\zeta| \le R$ (so $|B_k(\zeta)| \ge 1 - |B_k(\zeta) + 1| > R$, hence $B_k(\zeta) \notin K_2$). Thus $\varphi_k(\mathbb{D}) \cap K = \emptyset$ for all $k \ge k_0$.

Since $[-r_k, r_k]$ is a geodesic segment in $(\mathbb{D}, k_\mathbb{D})$ and $\varphi_k$ is a complex geodesic, $\gamma_k^*(t) = \varphi_k((2t - 1) r_k)$ is a real-analytic geodesic segment in $\Omega$ escaping every compact $K \subset\subset \Omega$, with $\gamma_k^*(0) = (\psi(-r_k), 0) \to (i/2, 0) = p'$ and $\gamma_k^*(1) = (\psi(r_k), 0) \to (-i/2, 0) = q'$. Here $[p', q'] = [-i/2, i/2] \times \{0\} \subset \partial D \times \mathbb{D} \subset \partial\Omega$, while $(\mathbb{C}(p' - q') + q') \cap \Omega = (\mathbb{C} \times \{0\}) \cap (D \times \mathbb{D}) = D \times \{0\} \neq \emptyset$. $\square$

*Remark.* Replacing $D$ by a $\mathcal{C}^\infty$-smooth planar convex stadium containing $[-i/2, i/2]$ in its boundary shows that Conjecture 3.5 already fails for products of $\mathcal{C}^\infty$-smooth planar convex domains.

---

## 4. Theorem B: Strong Disproof of Conjecture 3.5 with No Non-Trivial Analytic Discs in $\partial\Omega$

A natural question after Theorem A is whether Conjecture 3.5 can be salvaged by excluding non-trivial analytic discs from $\partial\Omega$. Theorem B shows that the answer is **no**: Conjecture 3.5 still fails for bounded convex domains whose boundaries contain **no non-trivial analytic discs at all**, even for **non-essentially-visible** endpoints.

### Lemma 4.1 (Super-Flat Confocal-Ellipse Defining Functions)
Define $f : [0, 1/2] \to [0, \infty)$ by $f(0) := 0$ and $f(u) := \exp(-\exp(1/u))$ for $u \in (0, 1/2]$. Let $I_1 := [-1/4, 5/4] \subset \mathbb{R}$ and $i I_2 := [-3i/4, 3i/4] \subset i\mathbb{R}$, and define
$$s_1(w) := \frac{|w + 1/4| + |w - 5/4|}{2} - \frac{3}{4}, \qquad s_2(z) := \frac{|z - 3i/4| + |z + 3i/4|}{2} - \frac{3}{4},$$
$$u_1(w) := \frac{1}{4} s_1(w), \qquad u_2(z) := \frac{1}{4} s_2(z).$$
Let $W := \{ \zeta \in \mathbb{C} : |\zeta - 1/2| < 5/4 \}$, and set $\phi_1(w) := f(u_1(w))$ and $\phi_2(z) := f(u_2(z))$ on $W$. Then:
1. $f \in \mathcal{C}^\infty([0, 1/2])$ with $f^{(m)}(0^+) = 0$ for all $m \ge 0$, and $f'(u) > 0$, $f''(u) > 0$ for all $u \in (0, 1/2]$.
2. $u_1(W) \subset [0, 5/16] \subset [0, 1/2]$ and $u_2(W) \subset [0, 7/16] \subset [0, 1/2]$.
3. Both $\phi_1$ and $\phi_2$ are $\mathcal{C}^\infty$-smooth and convex on $W$, satisfy $\phi_1(w) = 0 \iff w \in I_1$ and $\phi_2(z) = 0 \iff z \in i I_2$, and are strictly subharmonic off their zero sets: $\Delta \phi_1(w) > 0$ for all $w \in W \setminus I_1$ and $\Delta \phi_2(z) > 0$ for all $z \in W \setminus i I_2$.

*Proof.*
1. For $u \in (0, 1/2]$, put $E := e^{1/u} \ge e^2 > 7$. Differentiating $f(u) = e^{-E}$ gives
   $$f'(u) = \frac{E}{u^2} e^{-E} > 0, \qquad f''(u) = \frac{E}{u^4}(E - 1 - 2u) e^{-E}.$$
   Since $E \ge e^2 > 7 > 2 \ge 1 + 2u$ on $(0, 1/2]$, we have $f''(u) > 0$ on $(0, 1/2]$. By induction, $f^{(m)}(u) = P_m(u^{-1}, E) e^{-E}$ for a polynomial $P_m$, so $f^{(m)}(u) \cdot u^{-M} \to 0$ as $u \to 0^+$ for all $m, M \ge 0$.
2. For $w \in W$, $|w - 1/2| < 5/4$, so $|w + 1/4| = |(w - 1/2) + 3/4| < 2$ and $|w - 5/4| = |(w - 1/2) - 3/4| < 2$, hence $0 \le s_1(w) < 2 - 3/4 = 5/4$ and $u_1(w) < 5/16$. For $z \in W$, $|z| \le |z - 1/2| + 1/2 < 7/4$, so $|z \pm 3i/4| < 7/4 + 3/4 = 5/2$, hence $0 \le s_2(z) < 5/2 - 3/4 = 7/4$ and $u_2(z) < 7/16$.
3. By the triangle inequality, $s_1(w) \ge 0$ with equality if and only if $w \in I_1$; moreover $s_1$ is convex on $\mathbb{C}$ as the average of two Euclidean norms minus a constant. Since $f$ is increasing and convex on $[0, 1/2]$, $\phi_1 = f \circ u_1$ is convex on $W$ and vanishes precisely on $I_1$. For $\mathcal{C}^\infty$-smoothness across $I_1$ (including the endpoints $-1/4$ and $5/4$), observe that by the triangle inequality,
   $$|w + 1/4| \le |w - 5/4| + 3/2 \implies s_1(w) \le |w - 5/4|,$$
   and symmetrically $s_1(w) \le |w + 1/4|$. Hence $\min(|w + 1/4|, |w - 5/4|) \ge s_1(w) = 4 u_1(w) > 0$ on $\mathbb{C} \setminus I_1$. Every $m$-th real partial derivative of $w \mapsto |w - a|$ is bounded by $C_m |w - a|^{1 - m} \le C_m (4 u_1(w))^{1 - m}$. By Faà di Bruno's formula, every $m$-th partial derivative of $\phi_1 = f \circ u_1$ on $W \setminus I_1$ is bounded by a finite sum of terms $C'_{m,j} |f^{(j)}(u_1(w))| u_1(w)^{j - m}$ ($1 \le j \le m$), each tending to $0$ as $u_1(w) \to 0^+$. Thus every partial derivative of $\phi_1$ extends continuously to $0$ on $I_1$, so $\phi_1 \in \mathcal{C}^\infty(W)$.

   Finally, on $W \setminus I_1$, the real gradient $\nabla s_1(w) = \frac{1}{2}\left(\frac{w + 1/4}{|w + 1/4|} + \frac{w - 5/4}{|w - 5/4|}\right)$ vanishes if and only if $(w + 1/4)/|w + 1/4| = -(w - 5/4)/|w - 5/4|$, i.e., $w \in (-1/4, 5/4) \subset I_1$. Therefore $|\nabla u_1(w)| > 0$ on $W \setminus I_1$. Because $u_1$ is convex ($\Delta u_1 \ge 0$) and $f', f'' > 0$ on $(0, 1/2]$,
   $$\Delta \phi_1(w) = f''(u_1(w)) |\nabla u_1(w)|^2 + f'(u_1(w)) \Delta u_1(w) \ge f''(u_1(w)) |\nabla u_1(w)|^2 > 0 \qquad \forall w \in W \setminus I_1.$$
   The proof for $\phi_2$ is identical upon rotating by $i$ and translating by $1/2$. $\square$

### Theorem B (Strong Disproof of Conjecture 3.5 Without Boundary Analytic Discs)
Let $B := \{ (z, w) \in \mathbb{C}^2 : |z - 1/2|^2 + |w - 1/2|^2 < 1 \}$ and define
$$\Omega := \left\{ (z, w) \in B : \mathrm{Re}\, z > \phi_1(w) \ \text{ and } \ \mathrm{Re}\, w < 1 - \phi_2(z) \right\} \subset \mathbb{C}^2.$$
Then:
1. $\Omega$ is a non-empty bounded convex domain in $\mathbb{C}^2$.
2. $\partial\Omega$ contains **no non-trivial analytic discs**.
3. The points $p := (i/2, 0)$ and $q := (-i/2, 1)$ lie in $\partial\Omega$ and are **not essentially visible** in $\Omega$: explicitly, setting $\varepsilon_k := \exp(-\exp(k))$ and $\eta_k := (2 k)^{-1/2}$ for $k \ge 200$, the sequences
   $$z_k := \left(\varepsilon_k + \frac{i}{2}, \, 0\right) \in \Omega, \qquad w_k := \left(\frac{\eta_k}{2} - \frac{i}{2}, \, 1 - \varepsilon_k\right) \in \Omega$$
   satisfy $z_k \to p$, $w_k \to q$, and for **every** compact set $K \subset\subset \Omega$ there exists $k_0$ such that for all $k \ge k_0$, **every** Kobayashi geodesic segment $\gamma_k : [0, 1] \to \Omega$ joining $z_k$ to $w_k$ satisfies $\gamma_k([0, 1]) \cap K = \emptyset$.
4. For any such sequence $\{\gamma_k\}$ of non-visible geodesic segments, $p, q \in \Gamma(\{\gamma_k\})$ ($p \neq q$) satisfy:
   - $\{ t p + (1 - t) q : 0 \le t \le 1 \} \subset \partial\Omega$, and
   - $(\mathbb{C}(p - q) + q) \cap \Omega \neq \emptyset$, explicitly containing $\left(\frac{1}{100} + \frac{i}{2}, \frac{i}{100}\right) \in \Omega$.

*Proof.*
**Step 1 (Bounded convex domain):** Notice $\overline{B} \subset W \times W$, so $\phi_1$ and $\phi_2$ are $\mathcal{C}^\infty$ and convex on an open neighborhood of $\overline{B}$. Thus $\Omega$ is the intersection of three open convex sets in $W \times W$: $B$, $\{ \phi_1(w) - \mathrm{Re}\, z < 0 \}$, and $\{ \mathrm{Re}\, w + \phi_2(z) - 1 < 0 \}$. It is bounded ($\Omega \subset B$) and non-empty: $(1/2, 1/2) \in B$, $\phi_1(1/2) = 0 < 1/2 = \mathrm{Re}(1/2)$, and $u_2(1/2) = \frac{1}{4}(\frac{\sqrt{13}}{4} - \frac{3}{4}) < 0.04$, so $\phi_2(1/2) < \exp(-\exp(25)) \ll 1/2$, whence $\mathrm{Re}(1/2) < 1 - \phi_2(1/2)$.

**Step 2 (No non-trivial analytic discs in $\partial\Omega$):** Because $\Omega = \{ g_0 < 0, \, g_1 < 0, \, g_2 < 0 \}$ for continuous functions $g_0(z, w) = |z - 1/2|^2 + |w - 1/2|^2 - 1$, $g_1(z, w) = \phi_1(w) - \mathrm{Re}\, z$, and $g_2(z, w) = \mathrm{Re}\, w + \phi_2(z) - 1$ on $W \times W$, we have $\partial\Omega \subseteq \partial B \cup \Sigma_1 \cup \Sigma_2$, where
$$\Sigma_1 := \{ (z, w) \in \overline{B} : \mathrm{Re}\, z = \phi_1(w) \}, \qquad \Sigma_2 := \{ (z, w) \in \overline{B} : \mathrm{Re}\, w = 1 - \phi_2(z) \}.$$
Let $h = (h_1, h_2) : \mathbb{D} \to \partial\Omega$ be holomorphic. The closed sets $E_0 := h^{-1}(\partial B)$, $E_1 := h^{-1}(\Sigma_1)$, and $E_2 := h^{-1}(\Sigma_2)$ cover $\mathbb{D}$. By the Baire Category Theorem, at least one $E_j$ contains a non-empty open disc $U \subset \mathbb{D}$.
- If $U \subseteq E_0$, then $|h_1 - 1/2|^2 + |h_2 - 1/2|^2 \equiv 1$ on $U$. Taking the Laplacian gives $4(|h_1'|^2 + |h_2'|^2) \equiv 0$ on $U$, so $h$ is constant on $U$ and hence on $\mathbb{D}$ by the identity theorem.
- If $U \subseteq E_1$, then $\phi_1 \circ h_2 = \mathrm{Re}\, h_1$ is harmonic on $U$. If $h_2(U) \subseteq I_1 \subset \mathbb{R}$, then $h_2$ is constant on $U$ by the open mapping theorem. Otherwise, there exists $\zeta_0 \in U$ with $h_2(\zeta_0) \notin I_1$, and hence an open disc $V \subseteq U$ around $\zeta_0$ with $h_2(V) \subset W \setminus I_1$. By Lemma 4.1(3), $\Delta \phi_1 > 0$ on $W \setminus I_1$, so on $V$,
  $$0 = \Delta(\phi_1 \circ h_2) = (\Delta \phi_1)(h_2) |h_2'|^2 \implies h_2' \equiv 0 \text{ on } V,$$
  so again $h_2$ is constant on $U$. Thus $\mathrm{Re}\, h_1 = \phi_1(h_2)$ is constant on $U$, so $h_1$ is constant on $U$, and $h$ is constant on $\mathbb{D}$.
- If $U \subseteq E_2$, the identical argument applied to $\phi_2 \circ h_1 = 1 - \mathrm{Re}\, h_2$ shows $h_1$ and then $h_2$ are constant on $U$, hence $h$ is constant on $\mathbb{D}$.

**Step 3 (Boundary segment $[p, q] \subset \partial\Omega$ and interior intersection of $\mathbb{C}(p - q) + q$):** For every $t \in [0, 1]$, put $x(t) := t p + (1 - t) q = ((t - 1/2) i, \, 1 - t)$. Then:
- $|(t - 1/2) i - 1/2|^2 + |(1 - t) - 1/2|^2 = \frac{1}{4} + 2(t - \frac{1}{2})^2 \le \frac{3}{4} < 1$, so $x(t) \in B$;
- $1 - t \in [0, 1] \subset I_1 \implies \phi_1(1 - t) = 0 = \mathrm{Re}((t - 1/2) i)$, so $x(t) \notin \Omega$;
- $(t - 1/2) i \in [-i/2, i/2] \subset i I_2 \implies \phi_2((t - 1/2) i) = 0$.

For any $\delta \in (0, 1/100]$, put $x_\delta(t) := (\delta + (t - 1/2) i, \, 1 - t - \delta)$. Then $x_\delta(t) \in B$ (by continuity, since $|x(t) - (1/2, 1/2)|^2 \le 3/4$), $1 - t - \delta \in [-1/100, 1] \subset I_1$ so $\phi_1(1 - t - \delta) = 0 < \delta = \mathrm{Re}(\delta + (t - 1/2) i)$, and by the inequality $\sqrt{a^2 + \delta^2} \le a + \delta^2/(2a)$ with $a = 3/4 \pm (t - 1/2) \ge 1/4$,
$$s_2(\delta + (t - 1/2) i) \le \frac{\delta^2}{4(1/4)} + \frac{\delta^2}{4(1/4)} = 2 \delta^2 \implies u_2(\delta + (t - 1/2) i) \le \frac{\delta^2}{2} \le 5 \cdot 10^{-5},$$
whence $\phi_2(\delta + (t - 1/2) i) \le \exp(-\exp(20000)) < \delta \le t + \delta = 1 - \mathrm{Re}(1 - t - \delta)$. Thus $x_\delta(t) \in \Omega$ and $x_\delta(t) \to x(t)$ as $\delta \to 0^+$, proving $[p, q] \subset \partial\Omega$.

For the complex affine line $\mathbb{C}(p - q) + q = \{ (-i/2 + \lambda i, \, 1 - \lambda) : \lambda \in \mathbb{C} \}$, setting $\lambda = 1 - i/100$ gives the point $(z_*, w_*) = (1/100 + i/2, \, i/100)$:
- $|z_* - 1/2|^2 + |w_* - 1/2|^2 = 0.49^2 + 0.5^2 + 0.5^2 + 0.01^2 = 0.7402 < 1$;
- $s_1(i/100) \le \frac{10^{-4}}{4(1/4)} + \frac{10^{-4}}{4(5/4)} < 2 \cdot 10^{-4}$, so $u_1(w_*) < 5 \cdot 10^{-5}$ and $\phi_1(w_*) < \exp(-\exp(20000)) < 1/100 = \mathrm{Re}\, z_*$;
- $s_2(1/100 + i/2) \le \frac{10^{-4}}{4(1/4)} + \frac{10^{-4}}{4(5/4)} < 2 \cdot 10^{-4}$, so $\phi_2(z_*) < \exp(-\exp(20000)) < 1 = 1 - \mathrm{Re}\, w_*$.
Hence $(1/100 + i/2, \, i/100) \in (\mathbb{C}(p - q) + q) \cap \Omega \neq \emptyset$.

**Step 4 (Embedded product of rectangles $R_k^{(1)} \times R_k^{(2)} \subset \Omega$):** For $k \ge 200$, we have $\eta_k = (2 k)^{-1/2} \le 1/20$ and $\varepsilon_k = \exp(-\exp(k)) < \eta_k / 100$. Define the open rectangles
$$R_k^{(1)} := \left(\frac{\varepsilon_k}{2}, \, \eta_k\right) + i\left(-\frac{1}{2} - \eta_k, \, \frac{1}{2} + \eta_k\right), \qquad R_k^{(2)} := \left(-\eta_k, \, 1 - \frac{\varepsilon_k}{2}\right) + i(-\eta_k, \, \eta_k).$$
Let $(z, w) = (x + i y, \, u + i v) \in R_k^{(1)} \times R_k^{(2)}$.
- **Ball bound:** Since $x \in (0, 1/20)$, $|y| < 0.55$, $u \in (-0.05, 1)$, and $|v| < 0.05$,
  $$|z - 1/2|^2 + |w - 1/2|^2 < 0.5^2 + 0.55^2 + 0.55^2 + 0.05^2 = 0.8575 < 1.$$
- **First boundary bound:** Since $u + 1/4 \ge 1/4 - 1/20 = 1/5$ and $5/4 - u \ge 1/4 > 1/5$, using $\sqrt{a^2 + v^2} \le a + v^2/(2a)$ gives
  $$s_1(u + i v) \le \frac{v^2}{4(1/5)} + \frac{v^2}{4(1/5)} = \frac{5}{2} v^2 < \frac{5}{2} \eta_k^2 \implies u_1(w) = \frac{1}{4} s_1(w) < \frac{5}{8} \eta_k^2 < \eta_k^2 = \frac{1}{2 k}.$$
  Hence $\phi_1(w) < \exp(-\exp(2 k)) < \frac{1}{2} \exp(-\exp(k)) = \frac{\varepsilon_k}{2} < \mathrm{Re}\, z$, where the middle inequality holds because $e^{2k} - e^k > e^k > \log 2$ for all $k \ge 1$.
- **Second boundary bound:** Since $3/4 - |y| > 3/4 - 0.55 = 1/5$, the same estimate gives
  $$s_2(x + i y) \le \frac{x^2}{4(1/5)} + \frac{x^2}{4(1/5)} = \frac{5}{2} x^2 < \frac{5}{2} \eta_k^2 \implies u_2(z) < \frac{1}{2 k},$$
  so $\phi_2(z) < \exp(-\exp(2 k)) < \frac{\varepsilon_k}{2} < 1 - \mathrm{Re}\, w$.

Thus $R_k^{(1)} \times R_k^{(2)} \subset \Omega$ for all $k \ge 200$, and clearly $z_k, w_k \in R_k^{(1)} \times R_k^{(2)}$.

**Step 5 (Explicit upper bound on $k_\Omega(z_k, w_k)$):** By holomorphic contractivity of the inclusion $R_k^{(1)} \times R_k^{(2)} \hookrightarrow \Omega$ and the product formula,
$$k_\Omega(z_k, w_k) \le \max\left\{ k_{R_k^{(1)}}\left(\varepsilon_k + \frac{i}{2}, \, \frac{\eta_k}{2} - \frac{i}{2}\right), \; k_{R_k^{(2)}}(0, \, 1 - \varepsilon_k) \right\}.$$
We bound each term by elementary disc chains:
- *First factor:* The open disc $D_1 := D\left(\frac{\eta_k}{2} + \frac{i}{2}, \, \frac{\eta_k - \varepsilon_k}{2}\right)$ lies in $R_k^{(1)}$ (its real projection is $(\varepsilon_k/2, \eta_k - \varepsilon_k/2)$ and its imaginary projection is $(\frac{1}{2} - \frac{\eta_k - \varepsilon_k}{2}, \frac{1}{2} + \frac{\eta_k - \varepsilon_k}{2})$). Writing $r_1 = (\eta_k - \varepsilon_k)/2$ and $d_1 = \eta_k/2 - \varepsilon_k = r_1 - \varepsilon_k/2$,
  $$k_{R_k^{(1)}}\left(\varepsilon_k + \frac{i}{2}, \, \frac{\eta_k}{2} + \frac{i}{2}\right) \le k_{D_1}\left(\varepsilon_k + \frac{i}{2}, \, \frac{\eta_k}{2} + \frac{i}{2}\right) = \frac{1}{2}\log\frac{r_1 + d_1}{r_1 - d_1} = \frac{1}{2}\log\frac{\eta_k - \frac{3}{2}\varepsilon_k}{\frac{1}{2}\varepsilon_k} \le \frac{1}{2}\log\frac{2\eta_k}{\varepsilon_k} \le \frac{1}{2}\log\frac{1}{\varepsilon_k},$$
  since $2\eta_k \le 1/10 < 1$. Along the vertical segment $\sigma_1(y) = \frac{\eta_k}{2} + i y$ ($y \in [-1/2, 1/2]$), every point is the center of a disc of radius $\rho_k := \frac{\eta_k - \varepsilon_k}{2} > \frac{\eta_k}{3}$ contained in $R_k^{(1)}$, so $\kappa_{R_k^{(1)}}(\sigma_1(y); -i) \le 1/\rho_k < 3/\eta_k$. Integrating over length $1$ yields
  $$k_{R_k^{(1)}}\left(\varepsilon_k + \frac{i}{2}, \, \frac{\eta_k}{2} - \frac{i}{2}\right) \le \frac{1}{2}\log\frac{1}{\varepsilon_k} + \frac{3}{\eta_k} = \frac{1}{2} e^k + 3\sqrt{2 k}.$$
- *Second factor:* Along the real segment $[0, 1 - \eta_k]$, every point is the center of a disc of radius $\eta_k / 2$ contained in $R_k^{(2)}$, so $\kappa_{R_k^{(2)}}(u; 1) \le 2/\eta_k$ and $k_{R_k^{(2)}}(0, 1 - \eta_k) \le 2/\eta_k$. Next, the open disc $D_2 := D(1 - \eta_k, \, \eta_k - \varepsilon_k/2)$ lies in $R_k^{(2)}$, with $r_2 = \eta_k - \varepsilon_k/2$ and $d_2 = \eta_k - \varepsilon_k = r_2 - \varepsilon_k/2$, giving
  $$k_{R_k^{(2)}}(1 - \eta_k, 1 - \varepsilon_k) \le \frac{1}{2}\log\frac{r_2 + d_2}{r_2 - d_2} = \frac{1}{2}\log\frac{2\eta_k - \frac{3}{2}\varepsilon_k}{\frac{1}{2}\varepsilon_k} \le \frac{1}{2}\log\frac{4\eta_k}{\varepsilon_k} \le \frac{1}{2}\log\frac{1}{\varepsilon_k},$$
  since $4\eta_k \le 1/5 < 1$. Hence $k_{R_k^{(2)}}(0, 1 - \varepsilon_k) \le \frac{1}{2} e^k + 2\sqrt{2 k}$.

Combining both bounds yields
$$k_\Omega(z_k, w_k) \le \frac{1}{2} e^k + 3\sqrt{2 k} \qquad \text{for all } k \ge 200.$$

**Step 6 (Lower bound for hitting any compact $K \subset\subset \Omega$):** On the right half-plane $\mathbb{H}_R = \{ \mathrm{Re}\,\zeta > 0 \}$, the infinitesimal metric is $\kappa_{\mathbb{H}_R}(\zeta; v) = |v|/(2\,\mathrm{Re}\,\zeta) \ge |\mathrm{Re}\, v|/(2\,\mathrm{Re}\,\zeta)$, so integrating along any curve gives $k_{\mathbb{H}_R}(\zeta_1, \zeta_2) \ge \frac{1}{2}\left|\log(\mathrm{Re}\,\zeta_2 / \mathrm{Re}\,\zeta_1)\right|$.

Let $K \subset\subset \Omega$ be compact. Since $\Omega \subset \{ \mathrm{Re}\, z > 0 \} \cap \{ \mathrm{Re}\, w < 1 \}$, the quantities
$$\alpha_K := \min_{(z, w) \in K} \mathrm{Re}\, z > 0, \qquad \beta_K := \min_{(z, w) \in K} (1 - \mathrm{Re}\, w) > 0$$
are strictly positive. For any $k \ge 200$ with $\varepsilon_k < \min(\alpha_K, \beta_K)$ and any $x = (z, w) \in K$, holomorphic contractivity of $\pi_1 : \Omega \to \mathbb{H}_R$ and $1 - \pi_2 : \Omega \to \mathbb{H}_R$ gives
$$k_\Omega(z_k, x) \ge k_{\mathbb{H}_R}(\varepsilon_k + i/2, \, z) \ge \frac{1}{2}\log\frac{\alpha_K}{\varepsilon_k} = \frac{1}{2} e^k + \frac{1}{2}\log\alpha_K,$$
$$k_\Omega(w_k, x) \ge k_{\mathbb{H}_R}(\varepsilon_k, \, 1 - w) \ge \frac{1}{2}\log\frac{\beta_K}{\varepsilon_k} = \frac{1}{2} e^k + \frac{1}{2}\log\beta_K.$$
If a geodesic segment $\gamma_k : [0, 1] \to \Omega$ joining $z_k$ to $w_k$ passed through $x \in K$, then
$$\frac{1}{2} e^k + 3\sqrt{2 k} \ge k_\Omega(z_k, w_k) = k_\Omega(z_k, x) + k_\Omega(x, w_k) \ge e^k + \frac{1}{2}\log(\alpha_K \beta_K),$$
which rearranges to $\frac{1}{2} e^k - 3\sqrt{2 k} \le -\frac{1}{2}\log(\alpha_K \beta_K)$. Since $\frac{1}{2} e^k - 3\sqrt{2 k} \to +\infty$ as $k \to \infty$, this is impossible for all sufficiently large $k \ge k_0$. Hence every geodesic segment $\gamma_k$ joining $z_k$ to $w_k$ avoids $K$ for all $k \ge k_0$, completing the proof. $\square$

---

## 5. Theorem C: Disproof of Literal Conjecture 3.11 and Analysis of the Compactified Formulation

### Theorem C.1 (Remark: The Literal Euclidean Topology in Conjecture 3.11 Is a Misprint)
Let $\Omega \subset \mathbb{C}^N$ be **any** bounded domain with Euclidean diameter $D := \sup_{z, w \in \Omega} \|z - w\|_2 < \infty$, and let $z_0 \in \Omega$. Then every curve $\gamma \in \mathcal{G}_{z_0}$ (with domain $I_\gamma = [0, R]$ or $[0, +\infty)$) is $D$-Lipschitz with respect to the Euclidean metric on $[0, +\infty)$:
$$\|\gamma(t) - \gamma(s)\|_2 \le D |t - s| \qquad \forall s, t \in I_\gamma.$$
In particular, $\mathcal{G}_{z_0}$ is uniformly equicontinuous as a family of functions from $([0, +\infty), |\cdot|)$ to $(\mathbb{C}^N, \|\cdot\|_2)$ on **every** bounded convex domain (visible or non-visible), so the literal statement of Conjecture 3.11 fails trivially as a misstated topology (e.g., on the bidisc $\mathbb{D}^2$, where $\mathcal{G}_{(0,0)}$ is uniformly $2\sqrt{2}$-Lipschitz yet $\mathbb{D}^2$ is not visible and even admits the non-landing geodesic ray $\gamma(s) = (\tanh s, \, \frac{1}{2}\sin s)$).

*Proof.* For any $z \in \Omega$, we have $\Omega \subseteq B_2(z, D) := \{ w \in \mathbb{C}^N : \|w - z\|_2 < D \}$. By holomorphic contractivity of the Kobayashi–Royden metric under the inclusion $\Omega \hookrightarrow B_2(z, D)$,
$$\kappa_\Omega(z; v) \ge \kappa_{B_2(z, D)}(z; v) = \frac{\|v\|_2}{D} \qquad \forall v \in \mathbb{C}^N.$$
(Indeed, for any holomorphic $h : \mathbb{D} \to B_2(z, D)$ with $h(0) = z$ and $h'(0)\xi = v$ ($v \neq 0$), applying Schwarz's lemma to $\zeta \mapsto \langle h(\zeta) - z, v / \|v\|_2 \rangle / D$ yields $\|v\|_2 / (D |\xi|) \le 1$, hence $|\xi| \ge \|v\|_2 / D$.) Therefore, for any $\gamma \in \mathcal{G}_{z_0}$, we have $\kappa_\Omega(\gamma(r); \gamma'(r)) = 1$ for a.e. $r \in I_\gamma$, so $\|\gamma'(r)\|_2 \le D$ for a.e. $r \in I_\gamma$. Since $\gamma$ is absolutely continuous, for all $s \le t$ in $I_\gamma$,
$$\|\gamma(t) - \gamma(s)\|_2 = \left\|\int_s^t \gamma'(r)\, dr\right\|_2 \le \int_s^t \|\gamma'(r)\|_2\, dr \le D(t - s).$$
For the bidisc $\mathbb{D}^2$ with $z_0 = (0, 0)$, the curve $\gamma(s) = (\tanh s, \, \frac{1}{2}\sin s)$ satisfies $\kappa_\mathbb{D}(\tanh s; \mathrm{sech}^2 s) = 1$ and $\kappa_\mathbb{D}(\frac{1}{2}\sin s; \frac{1}{2}\cos s) = \frac{\frac{1}{2}|\cos s|}{1 - \frac{1}{4}\sin^2 s} \le \frac{2}{3} < 1$, so $\kappa_{\mathbb{D}^2}(\gamma(s); \gamma'(s)) = 1$ everywhere and $k_{\mathbb{D}^2}(\gamma(s), \gamma(t)) = \max(|t - s|, k_\mathbb{D}(\frac{1}{2}\sin s, \frac{1}{2}\sin t)) = |t - s|$. Thus $\gamma \in \mathcal{G}_{(0,0)}$ is a unit-speed geodesic ray that fails to land, while the entire family $\mathcal{G}_{(0,0)}$ is uniformly $\sqrt{2}$-Lipschitz (and $2\sqrt{2}$-Lipschitz) on $([0, +\infty), |\cdot|)$. $\square$

### The Intended Compactified Formulation and Failure of $(\mathrm{UC}_\infty)$ on a Smooth Non-Visible Domain

Bracci–Ökten's remark preceding Conjecture 3.11 ("In particular, all geodesic rays land") suggests endowing $[0, +\infty)$ with a compactified uniform structure. Under our interpretation via the compactification $[0, +\infty) \hookrightarrow [0, 1)$, $s \mapsto \tanh s$, i.e., the metric $d_{\tanh}(s, t) := |\tanh s - \tanh t|$ (analogous to the Euclidean metric on $\mathbb{D}$ in Nikolov's Theorem 3.6), we establish the following equivalence and test case.

**Proposition C.2 (Characterization of $d_{\tanh}$-Equicontinuity and Forward Implication).**
Let $\Omega \subset \mathbb{C}^N$ be a bounded convex domain and $z_0 \in \Omega$.
1. $\mathcal{G}_{z_0}$ is uniformly equicontinuous from $([0, +\infty), d_{\tanh})$ to $(\mathbb{C}^N, \|\cdot\|_2)$ if and only if it satisfies the uniform Cauchy condition at $+\infty$:
   $$(\mathrm{UC}_\infty) \qquad \forall \varepsilon > 0, \; \exists T > 0 \ \text{such that } \forall \gamma \in \mathcal{G}_{z_0}, \; \forall s, t \in I_\gamma \cap [T, +\infty), \; \|\gamma(s) - \gamma(t)\|_2 < \varepsilon.$$
2. If $\Omega$ is visible, then $\mathcal{G}_{z_0}$ satisfies $(\mathrm{UC}_\infty)$.

*Proof.*
1. If $\mathcal{G}_{z_0}$ is $d_{\tanh}$-uniformly equicontinuous, given $\varepsilon > 0$ let $\delta > 0$ be the modulus and pick $T > 0$ with $1 - \tanh T < \delta$; then $s, t \ge T \implies |\tanh s - \tanh t| \le 1 - \tanh T < \delta \implies \|\gamma(s) - \gamma(t)\|_2 < \varepsilon$. Conversely, assume $(\mathrm{UC}_\infty)$ and let $\varepsilon > 0$. Choose $T > 0$ for $\varepsilon/2$ in $(\mathrm{UC}_\infty)$, and set $\delta := \min\big(\tanh(T + 1) - \tanh(T), \; \frac{\varepsilon}{2 D \cosh^2(T + 1)}\big) > 0$, where $D = \mathrm{diam}(\Omega)$. For any $\gamma \in \mathcal{G}_{z_0}$ and $s \le t$ in $I_\gamma$ with $\tanh t - \tanh s < \delta$: if $s \ge T$, then $\|\gamma(t) - \gamma(s)\|_2 < \varepsilon/2 < \varepsilon$; if $s < T$, then $\tanh t < \tanh T + (\tanh(T + 1) - \tanh T) = \tanh(T + 1)$, so $s \le t < T + 1$. By the mean value theorem, $\tanh t - \tanh s = \mathrm{sech}^2(\xi)(t - s) \ge (t - s)/\cosh^2(T + 1)$, hence $t - s \le \cosh^2(T + 1)\delta \le \varepsilon/(2 D)$, and Theorem C.1 gives $\|\gamma(t) - \gamma(s)\|_2 \le D(t - s) \le \varepsilon/2 < \varepsilon$.
2. Suppose $(\mathrm{UC}_\infty)$ fails. Then there exist $\varepsilon_0 > 0$, $\gamma_k \in \mathcal{G}_{z_0}$, and $k \le s_k < t_k$ in $I_{\gamma_k}$ with $\|\gamma_k(s_k) - \gamma_k(t_k)\|_2 \ge \varepsilon_0$. Passing to a subsequence, $\gamma_k(s_k) \to p \in \partial\Omega$ and $\gamma_k(t_k) \to q \in \partial\Omega$ (since $k_\Omega(z_0, \gamma_k(s_k)) = s_k \ge k \to \infty$ and $k_\Omega(z_0, \gamma_k(t_k)) = t_k \to \infty$), with $\|p - q\|_2 \ge \varepsilon_0 > 0$, so $p \neq q$. For every $r \in [s_k, t_k]$, $k_\Omega(z_0, \gamma_k(r)) = r \ge k$, so the geodesic segments $\gamma_k|_{[s_k, t_k]}$ escape every compact $K \subset\subset \Omega$, contradicting visibility of $\Omega$. $\square$

**Proposition C.3 (Failure of $(\mathrm{UC}_\infty)$ on a $\mathcal{C}^\infty$-Smooth Non-Visible Domain Without Analytic Discs).**
Let $\tilde{f}(u) := \exp(e^4 - e^{1/u})$ for $u \in (0, 1/4]$ and $\tilde{f}(0) := 0$. Let $s_0(w) := \frac{|w - 1| + |w + 1|}{2} - 1$, $u_0(w) := \frac{1}{4} s_0(w)$, and define
$$\Omega_{\mathrm{sm}} := \left\{ (z, w) \in \mathbb{C}^2 : |z + 1|^2 + \tilde{f}(u_0(w)) < 1, \; u_0(w) < \frac{1}{4} \right\}.$$
Then:
1. $\Omega_{\mathrm{sm}}$ is a $\mathcal{C}^\infty$-smooth bounded convex domain in $\mathbb{C}^2$ whose boundary contains no non-trivial analytic discs.
2. $\Omega_{\mathrm{sm}}$ is not visible (the boundary points $(0, -1/2)$ and $(0, 1/2)$ are not even essentially visible).
3. With $z_0 := (-1, 0) \in \Omega_{\mathrm{sm}}$, the family $\mathcal{G}_{z_0}$ fails $(\mathrm{UC}_\infty)$ (lending evidence for the converse of compactified Conjecture 3.11 even on smooth infinite-type non-visible domains).

*Proof.*
1. By Lemma 4.1(1), $\tilde{f} = e^{e^4} f$ is $\mathcal{C}^\infty$, strictly increasing, and strictly convex on $(0, 1/4]$ with $\tilde{f}(1/4) = 1$ and $\tilde{f}^{(m)}(0^+) = 0$ for all $m \ge 0$. Since $|z + 1|^2 \ge 0$ and $\tilde{f}(1/4) = 1$, the condition $|z + 1|^2 + \tilde{f}(u_0(w)) < 1$ automatically implies $u_0(w) < 1/4$, and on $\overline{\Omega_{\mathrm{sm}}}$ we have $u_0(w) \le 1/4 < 1/2$, so $\rho(z, w) := |z + 1|^2 + \tilde{f}(u_0(w)) - 1$ is $\mathcal{C}^\infty$ and convex on an open neighborhood of $\overline{\Omega_{\mathrm{sm}}}$. Moreover, $\nabla \rho \neq 0$ everywhere on $\partial\Omega_{\mathrm{sm}}$: if $z \neq -1$, $\nabla_z \rho = 2(z + 1) \neq 0$; if $z = -1$, then $\tilde{f}(u_0(w)) = 1 \implies u_0(w) = 1/4 > 0 \implies w \notin [-1, 1] \implies \nabla u_0(w) \neq 0$ and $\tilde{f}'(1/4) > 0$, so $\nabla_w \rho \neq 0$. Thus $\Omega_{\mathrm{sm}}$ is a $\mathcal{C}^\infty$-smooth bounded convex domain. If $h = (h_1, h_2) : \mathbb{D} \to \partial\Omega_{\mathrm{sm}}$ is holomorphic, then $|h_1 + 1|^2 + \tilde{f}(u_0(h_2)) \equiv 1$; both terms are subharmonic, so both are harmonic, forcing $h_1$ to be constant and then (by strict subharmonicity of $\tilde{f} \circ u_0$ off $[-1, 1]$ and the open mapping theorem on $[-1, 1]$) forcing $h_2$ to be constant.

2. Let $\varepsilon_k := \exp(-\exp(k))$ and $\eta_k := (2 k)^{-1/2}$ for $k \ge 3$. For $w = x + i y \in R_k := (-3/4, 3/4) + i(-\eta_k, \eta_k)$, we have $1 \pm x \ge 1/4$, so
   $$s_0(x + i y) \le \frac{y^2}{4(1/4)} + \frac{y^2}{4(1/4)} = 2 y^2 < 2\eta_k^2 = \frac{1}{k} \implies u_0(w) < \frac{1}{4 k},$$
   whence $\tilde{f}(u_0(w)) < \exp(e^4 - e^{4k}) < \exp(-e^k) = \varepsilon_k < 2\varepsilon_k - \varepsilon_k^2 = 1 - |-\varepsilon_k + 1|^2$ (for $k \ge 3$, $e^{4k} - e^4 > e^k$). Hence $\{-\varepsilon_k\} \times R_k \subset \Omega_{\mathrm{sm}}$, and a disc chain of radius $\eta_k / 2$ along $[-1/2, 1/2]$ gives $k_{\Omega_{\mathrm{sm}}}((-\varepsilon_k, -1/2), (-\varepsilon_k, 1/2)) \le 2/\eta_k = 2\sqrt{2 k}$. On the other hand, for any compact $K \subset\subset \Omega_{\mathrm{sm}}$, $r_K := \max_{(z, w) \in K} |z + 1| < 1$, and contractivity of $(z, w) \mapsto z + 1 : \Omega_{\mathrm{sm}} \to \mathbb{D}$ gives
   $$k_{\Omega_{\mathrm{sm}}}((-\varepsilon_k, \pm 1/2), K) \ge \mathrm{arctanh}(1 - \varepsilon_k) - \mathrm{arctanh}(r_K) \ge \frac{1}{2} e^k - C_K,$$
   so $k_{\Omega_{\mathrm{sm}}}((-\varepsilon_k, -1/2), K) + k_{\Omega_{\mathrm{sm}}}((-\varepsilon_k, 1/2), K) \ge e^k - 2 C_K > 2\sqrt{2 k}$ for all sufficiently large $k$. Thus $(0, -1/2)$ and $(0, 1/2)$ are not essentially visible.

3. For $k \ge 3$, set $y_k := (-\varepsilon_k, 1/2) \in \Omega_{\mathrm{sm}}$ and $\beta_k := \varepsilon_k^2$. For every $\zeta \in \mathbb{D}$, $f_1(\zeta) := (1 - \beta_k)\zeta - 1$ satisfies $1 - |f_1(\zeta) + 1|^2 > 1 - (1 - \beta_k)^2 > \beta_k$. Setting $\tilde{\eta}_k := (4 k)^{-1/2}$ and $\tilde{R}_k := (-3/4, 3/4) + i(-\tilde{\eta}_k, \tilde{\eta}_k)$, every $w \in \tilde{R}_k$ has $u_0(w) < 1/(8 k)$ and hence $\tilde{f}(u_0(w)) < \exp(e^4 - e^{8k}) < \exp(-2 e^k) = \beta_k$. Thus $\zeta \mapsto (f_1(\zeta), g(\zeta))$ maps $\mathbb{D}$ into $\Omega_{\mathrm{sm}}$ for every holomorphic $g : \mathbb{D} \to \tilde{R}_k$. Now put $\rho_k := (1 - \varepsilon_k)/(1 - \beta_k) = (1 + \varepsilon_k)^{-1} \in (0, 1)$, so $f_1(0) = -1$ and $f_1(\rho_k) = -\varepsilon_k$. Since $\tilde{R}_k$ is simply connected, a holomorphic map $g_k : \mathbb{D} \to \tilde{R}_k$ with $g_k(0) = 0$ and $g_k(\rho_k) = 1/2$ exists if and only if $k_{\tilde{R}_k}(0, 1/2) \le k_\mathbb{D}(0, \rho_k) = \mathrm{arctanh}(\rho_k)$. By a disc chain of radius $\tilde{\eta}_k/2$ along $[0, 1/2]$, $k_{\tilde{R}_k}(0, 1/2) \le 1/\tilde{\eta}_k = 2\sqrt{k}$, whereas $\mathrm{arctanh}(\rho_k) > \mathrm{arctanh}(1 - \varepsilon_k) \ge \frac{1}{2} e^k > 2\sqrt{k}$ for all $k \ge 3$. Therefore such $g_k$ exists, and combining with contractivity of $(z, w) \mapsto z + 1$ yields
   $$\mathrm{arctanh}(1 - \varepsilon_k) \le k_{\Omega_{\mathrm{sm}}}(z_0, y_k) \le \mathrm{arctanh}\left(\frac{1}{1 + \varepsilon_k}\right) = \mathrm{arctanh}(1 - \varepsilon_k) + \mathrm{arctanh}\left(\frac{\varepsilon_k}{2}\right) \le \mathrm{arctanh}(1 - \varepsilon_k) + \varepsilon_k,$$
   where we used the elementary identity $\frac{1}{2}\log\frac{2 + \varepsilon}{\varepsilon} - \frac{1}{2}\log\frac{2 - \varepsilon}{\varepsilon} = \frac{1}{2}\log\frac{2 + \varepsilon}{2 - \varepsilon} = \mathrm{arctanh}(\varepsilon/2) \le \varepsilon$ for $\varepsilon \in (0, 1]$.

   For each $k \ge 3$, let $\varphi_k(\zeta) = (F_k(\zeta) - 1, \, G_k(\zeta)) : \mathbb{D} \to \Omega_{\mathrm{sm}}$ be a complex geodesic with $\varphi_k(0) = z_0 = (-1, 0)$ and $\varphi_k(\tau_k) = y_k = (-\varepsilon_k, 1/2)$, where $\tau_k := \tanh(k_{\Omega_{\mathrm{sm}}}(z_0, y_k)) \in [1 - \varepsilon_k, \, (1 + \varepsilon_k)^{-1}]$. Set $R_k := \mathrm{arctanh}(\tau_k) \to +\infty$ and $\gamma_k(s) := \varphi_k(\tanh s)$ for $s \in [0, R_k]$; then $\gamma_k \in \mathcal{G}_{z_0}$. Passing to a subsequence by Montel's theorem, $F_k \to F : \mathbb{D} \to \overline{\mathbb{D}}$ and $G_k \to G : \mathbb{D} \to \mathbb{C}$ uniformly on compacta of $\mathbb{D}$. Note $F_k(0) = 0$ and $F_k(\tau_k) = 1 - \varepsilon_k$. For any fixed $r \in (0, 1)$ and all $k$ with $\tau_k > r$, the triangle inequality and Schwarz–Pick lemma give
   $$k_\mathbb{D}(0, F_k(r)) \ge k_\mathbb{D}(0, 1 - \varepsilon_k) - k_\mathbb{D}(F_k(r), F_k(\tau_k)) \ge \mathrm{arctanh}(1 - \varepsilon_k) - (\mathrm{arctanh}(\tau_k) - \mathrm{arctanh}(r)) \ge \mathrm{arctanh}(r) - \varepsilon_k.$$
   Letting $k \to \infty$ gives $|F(r)| \ge r$; since $F(0) = 0$ and $|F| \le 1$, Schwarz's lemma forces $F(\zeta) \equiv e^{i\theta}\zeta$ for some $\theta \in \mathbb{R}$. Moreover, Schwarz–Pick at $(r, \tau_k)$ gives
   $$\left|\frac{(1 - \varepsilon_k) - F_k(r)}{1 - (1 - \varepsilon_k) F_k(r)}\right|^2 \le \left(\frac{\tau_k - r}{1 - r \tau_k}\right)^2 \iff \frac{(1 - (1 - \varepsilon_k)^2)(1 - |F_k(r)|^2)}{|1 - (1 - \varepsilon_k) F_k(r)|^2} \ge \frac{(1 - \tau_k^2)(1 - r^2)}{(1 - r \tau_k)^2}.$$
   Since $1 - \varepsilon_k \le \tau_k \le 1 - \varepsilon_k + \varepsilon_k^2$, we have $(1 - \tau_k^2)/(1 - (1 - \varepsilon_k)^2) \to 1$ as $k \to \infty$. Dividing by $1 - (1 - \varepsilon_k)^2$ and taking $k \to \infty$ yields $(1 - r^2)/|1 - e^{i\theta} r|^2 \ge (1 - r^2)/(1 - r)^2$, so $|1 - e^{i\theta} r| \le 1 - r$ and thus $e^{i\theta} = 1$, i.e., $F(\zeta) \equiv \zeta$.

   Passing to the limit in $|F_k(\zeta)|^2 + \tilde{f}(u_0(G_k(\zeta))) < 1$ gives $|\zeta|^2 + \tilde{f}(u_0(G(\zeta))) \le 1$ on $\mathbb{D}$. Since $G$ is bounded holomorphic on $\mathbb{D}$, its radial limit $G^*(e^{i\theta})$ exists a.e. by Fatou's theorem and satisfies $\tilde{f}(u_0(G^*(e^{i\theta}))) = 0$, hence $G^*(e^{i\theta}) \in [-1, 1] \subset \mathbb{R}$ a.e. Thus $\mathrm{Im}\, G$ is a bounded harmonic function on $\mathbb{D}$ with zero boundary values a.e., so $\mathrm{Im}\, G \equiv 0$, $G$ is constant, and $G(\zeta) \equiv G(0) = 0$. Therefore $\varphi_k(\zeta) \to (\zeta - 1, 0)$ uniformly on compacta of $\mathbb{D}$.

   Now fix any $T > 0$. For all large $k$, $R_k > T$, $\gamma_k(T) = \varphi_k(\tanh T) \to (\tanh T - 1, 0)$, and $\gamma_k(R_k) = y_k = (-\varepsilon_k, 1/2) \to (0, 1/2)$. Hence
   $$\lim_{k \to \infty} \|\gamma_k(R_k) - \gamma_k(T)\|_2 = \sqrt{(1 - \tanh T)^2 + \frac{1}{4}} \ge \frac{1}{2}.$$
   Since $T > 0$ was arbitrary, $(\mathrm{UC}_\infty)$ fails for $\mathcal{G}_{z_0}$. $\square$

---

## 6. Numerical and Symbolic Verification Summary

The standalone standard-library script [verify.py](verify.py) executes cleanly under `python -O -W error verify.py` and prints `ALL CHECKS PASSED`. It independently verifies:
- **Theorem A:** Mutual invertibility and derivatives of $\Phi : D \to \mathbb{D}$ and $\psi : \mathbb{D} \to D$ on dense grids, boundary limits $\psi(\pm 1) = \mp i/2$, exact unit-speed geodesic distances and infinitesimal speeds for $\gamma_k$ in Part (i), monotone escape from compacta, $[p, q] \subset \partial\Omega$ and the explicit interior witness $(1/2 + i/2, i/2)$, and the Blaschke product bound $|B_k(\zeta) + 1| \le 2(1 - r_k^2)/(1 - R^2)$ in Part (ii).
- **Theorem B:** Strict monotonicity and strict convexity of $f(u) = \exp(-\exp(1/u))$ on $(0, 1/2]$, bounds $u_1 \le 1/4$ and $u_2 \le 3/8$ on $\overline{B}$, strict subharmonicity ($\Delta\phi_1 > 0$, $\Delta\phi_2 > 0$) via 5-point stencils off the flat segments, $[p, q] \subset \partial\Omega$ with inward approximations $x_\delta(t) \in \Omega$, the explicit interior witness $(1/100 + i/2, i/100) \in (\mathbb{C}(p - q) + q) \cap \Omega$, the quadratic estimates $s_1(u + iv) \le \frac{5}{2} v^2$ and $s_2(x + iy) \le \frac{5}{2} x^2$ on $R_k^{(1)} \times R_k^{(2)}$, the disc-chain upper bounds, and the diverging asymptotic gap $\frac{1}{2} e^k - 3\sqrt{2 k} \to +\infty$.
- **Theorem C:** Exact unit-speed and Lipschitz checks on the non-landing bidisc geodesic ray $\gamma(s) = (\tanh s, \frac{1}{2}\sin s)$, monotonicity/convexity of $\tilde{f}(u) = \exp(e^4 - e^{1/u})$ on $(0, 1/4]$, the exact excess identity $\mathrm{arctanh}((1 - \varepsilon)/(1 - \varepsilon^2)) - \mathrm{arctanh}(1 - \varepsilon) = \mathrm{arctanh}(\varepsilon/2) \le \varepsilon$, and the quadratic bound $s_0(x + i y) \le 2 y^2$ on $R_k$.

---

## 7. Honest Difficulty Rating

- **Overall rating: `3.5 / 10`** (on the `10 = GRH` scale).
- **Component breakdown:**
  - *Theorem A (product counterexample $D \times \mathbb{D}$ to Conjecture 3.5):* `2.5 / 10` — elementary product construction once a non-strictly-convex planar factor is chosen.
  - *Theorem B (no-analytic-discs counterexample $\Omega = \Omega_1 \cap \Omega_2 \cap B$ to Conjecture 3.5):* `3.5 / 10` — explicit several-complex-variables construction combining confocal-ellipse super-flat defining functions, Baire category elimination of boundary analytic discs, and an embedded rectangle-product factor-of-2 Kobayashi distance gap.
  - *Theorem C.1 (literal Conjecture 3.11 topology remark):* `1.0 / 10` — immediate consequence of holomorphic contractivity showing the stated Euclidean topology is a misprint; *Propositions C.2–C.3:* `2.5 / 10` — clean compactified characterization and smooth non-visible test domain.
- **Open remainder in `FORM-21841`:** The remaining conjectures of Bracci–Ökten (Conjectures 3.9, 4.8, 4.9, 5.1, the converse of compactified Conjecture 3.11, and Questions 3.3, 3.7, 3.10, 5.5) remain open and are left explicitly unaddressed here.

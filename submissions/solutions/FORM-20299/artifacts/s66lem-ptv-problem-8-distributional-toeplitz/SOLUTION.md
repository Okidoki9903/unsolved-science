# Sharp Order-Shift Resolution of Problem 8 of Perälä–Taskinen–Virtanen (`FORM-20299`)

## 1. Problem Identification & Primary Source

- **Catalog ID:** `FORM-20299` (*Mathematics — Analysis & PDEs*)
- **Primary Source:** Antti Perälä, Jari Taskinen, and Jani A. Virtanen, *"New results and open problems on Toeplitz operators in Bergman spaces"*, *New York Journal of Mathematics* **17a** (2011), pp. 147–164 (`https://nyjm.albany.edu/j/2011/17a-9v.pdf`, OpenAlex `W2125750818`).
- **Companion Paper (`[25]`):** A. Perälä, J. Taskinen, J. A. Virtanen, *"Toeplitz operators with distributional symbols on Bergman spaces"*, *Proc. Edinburgh Math. Soc.* **54** (2011), no. 2, 505–514 (`DOI: 10.1017/S001309151000026X`).
- **Exact Locator:** Section 3.3 (*The Berezin transform*, p. 158) and Section 6 (*Summary of open problems*, **Problem 8**, p. 162).

### Verbatim Statement (Section 6, p. 162)

> **Problem 8.** Assume that $a \in W_\nu^{-m,\infty}$ with $\tilde a(z) \to 0$ as $|z| \to 1$. Find out whether the function $a$ can then be represented in the following form
> $$(6.1) \qquad a = \sum_{\alpha \le m} (-1)^{|\alpha|} D^\alpha b_\alpha,$$
> where
> $$\mathrm{ess\,lim}_{r \to 1} \sup_{r < |z| < 1} |b_\alpha(z)| \nu^{-|\alpha|}(z) = 0.$$
> An affirmative answer implies that $T_a$ is compact on $A^p$, and hence provides a sufficient and necessary condition for $T_a$ to be compact.

*(In Eq. (6.1), the printed shorthand $\alpha \le m$ denotes $|\alpha| \le m$ as in Eq. (2.7) on p. 151, and Eq. (3.5) on p. 158 writes $\lim_{r\to 1} \mathrm{ess\,sup}_{|z|\ge r} \nu(z)^{-|\alpha|}|b_\alpha(z)| = 0$. Throughout, $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$, $dA(z) = \frac{1}{\pi}\,dx\,dy$ is normalized area measure, $\nu(z) = 1 - |z|^2$, $W_\nu^{m,1}(\mathbb{D})$ has norm $\|f; W_\nu^{m,1}\| = \sum_{|\alpha|\le m} \int_{\mathbb{D}} |D^\alpha f(z)| \nu(z)^{|\alpha|}\,dA(z)$, $W_\nu^{-m,\infty}(\mathbb{D}) \cong (W_\nu^{m,1}(\mathbb{D}))^*$ carries the quotient norm $\|a; W_\nu^{-m,\infty}\| = \inf \max_{|\alpha|\le m} \|\nu^{-|\alpha|} b_\alpha\|_{L^\infty(\mathbb{D})}$, and $\tilde a(z) = \langle |k_z|^2, a \rangle = \langle 1, a \circ \varphi_z \rangle$ is the distributional Berezin transform, where $k_z(w) = \frac{1-|z|^2}{(1-\bar z w)^2}$ and $\varphi_z(w) = \frac{z-w}{1-\bar z w}$.)*

### Prior-Art Context

- **Status of the Representation Question (Problem 8):** To our knowledge, neither the fixed-order obstruction (Part I) nor the sharp order-$(m+1)$ vanishing representation (Part II) has appeared previously. Sam Looi (*arXiv:2608.09131v1*, Proposition 6.1 and Remark 6.2) establishes the $A^2$ compactness criterion within the globally integrable subclass $L^1(\mathbb{D}) \cap W_\nu^{-m,\infty}(\mathbb{D})$ (and uses Möbius Sobolev covariance), while explicitly noting that those examples do not produce the vanishing representation requested in Problem 8.
- **Independent Routes to the $A^p$ Compactness Criterion (Part III):** The operator-level compactness equivalence $T_a$ compact on $A^p(\mathbb{D}) \iff \tilde a(z) \to 0$ ($1 < p < \infty$) can also be deduced independently from weak-localization theory—for instance, Isralowitz–Mitkovski–Wick (*arXiv:1306.0316v4*, Theorem 1.5 and Proposition 2.2), since $\nu(u)^{|\alpha|} |D^\alpha(k_z \overline{k_w})(u)| \le C_\alpha |k_z(u) k_w(u)|$ bounds $|\langle T_a k_z, k_w \rangle|$ by the same integral majorant used for bounded symbols, or via Lou–Rasila–Zhu (2026, Theorem B) using Möbius conjugation $T_{a\circ\varphi_z}$. Part II resolves the open representation question itself and recovers the $A^p$ compactness criterion directly inside the original Perälä–Taskinen–Virtanen framework (Theorem 4.2 of `[25]`).

---

## 2. Main Theorem (Sharp Order-Shift Resolution)

Let $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$, $\nu(z) = 1 - |z|^2$, and $m \in \mathbb{N}_0 = \{0, 1, 2, \dots\}$.

1. **(Part I — Negative answer at exact order $m$):** For every $m \in \mathbb{N}_0$, there exists an explicit symbol $a \in C^\infty(\mathbb{D}) \cap L^1(\mathbb{D}) \cap W_\nu^{-m,\infty}(\mathbb{D})$ with $\lim_{|z|\to 1^-} \tilde a(z) = 0$ that admits **no** representation of order $\le m$,
   $$a = \sum_{|\alpha| \le m} (-1)^{|\alpha|} D^\alpha b_\alpha, \qquad \lim_{r \to 1^-} \mathrm{ess\,sup}_{r < |z| < 1} \nu(z)^{-|\alpha|} |b_\alpha(z)| = 0 \quad (\forall |\alpha| \le m).$$
   Thus, at the same Sobolev order $m$, the literal answer to Problem 8 is **NO** for every $m \in \mathbb{N}_0$.

2. **(Part II — Sharp affirmative representation at order $m+1$):** For every $m \in \mathbb{N}_0$ and **every** distribution $a \in W_\nu^{-m,\infty}(\mathbb{D})$ satisfying $\lim_{|z|\to 1^-} \tilde a(z) = 0$, $a$ admits a representation of order $m+1$,
   $$a = \sum_{|\alpha| \le m+1} (-1)^{|\alpha|} D^\alpha b_\alpha,$$
   with $b_\alpha \in L^\infty_{\nu^{-|\alpha|}}(\mathbb{D})$ satisfying
   $$\lim_{r \to 1^-} \mathrm{ess\,sup}_{r < |z| < 1} \nu(z)^{-|\alpha|} |b_\alpha(z)| = 0 \qquad \text{for all } |\alpha| \le m+1.$$
   By Part I, the order shift $m \mapsto m+1$ is **exact and unimprovable**.

3. **(Part III — Direct PTV-framework $A^p$ compactness criterion):** Consequently, by Theorem 4.2 of Perälä–Taskinen–Virtanen `[25]` applied at order $m+1$ together with a direct kernel test for necessity, for every $m \in \mathbb{N}_0$, every $a \in W_\nu^{-m,\infty}(\mathbb{D})$, and every $1 < p < \infty$,
   $$T_a : A^p(\mathbb{D}) \to A^p(\mathbb{D}) \text{ is compact} \quad \Longleftrightarrow \quad \lim_{|z| \to 1^-} \tilde a(z) = 0.$$

---

## 3. Complete Unconditional Proof

### Notation & Conventions

Identify $\mathbb{C} \cong \mathbb{R}^2$ via $z = x + iy$, write $D^\alpha = \partial_x^{\alpha_1} \partial_y^{\alpha_2}$ for $\alpha = (\alpha_1, \alpha_2) \in \mathbb{N}_0^2$ with $|\alpha| = \alpha_1 + \alpha_2$, and use normalized area measure $dA(z) = \frac{1}{\pi}\,dx\,dy$. For $z \in \mathbb{D}$, $\varphi_z(w) = \frac{z-w}{1-\bar z w}$ satisfies $\varphi_z \circ \varphi_z = \mathrm{id}_{\mathbb{D}}$, $\varphi_z'(w) = \frac{|z|^2 - 1}{(1 - \bar z w)^2}$, and
$$1 - |\varphi_z(w)|^2 = \frac{(1-|z|^2)(1-|w|^2)}{|1 - \bar z w|^2} = \nu(w) |\varphi_z'(w)|, \qquad |k_z(w)|^2 = \frac{(1-|z|^2)^2}{|1 - \bar z w|^4} = |\varphi_z'(w)|^2.$$
For $a = \sum_{|\alpha|\le m} (-1)^{|\alpha|} D^\alpha b_\alpha \in W_\nu^{-m,\infty}(\mathbb{D})$ ($\nu^{-|\alpha|} b_\alpha \in L^\infty(\mathbb{D})$), the bilinear duality pairing with $f \in W_\nu^{m,1}(\mathbb{D})$ is
$$\langle f, a \rangle = \sum_{|\alpha|\le m} \int_{\mathbb{D}} (D^\alpha f)(w) \, b_\alpha(w)\,dA(w),$$
which is well-defined and independent of the representation because $C_c^\infty(\mathbb{D})$ is dense in $W_\nu^{m,1}(\mathbb{D})$ (Lemma 1).

---

### Proof of Part I (Counterexample at Exact Order $m$)

Fix $m \in \mathbb{N}_0$. Fix a nonzero **real-valued** function $\theta \in C_c^\infty(B(0, 1))$ with compact support strictly inside $B(0, 1)$ (for instance $\theta(u) = \exp(-1/(1/4 - |u|^2))\mathbf{1}_{|u|<1/2} \in C_c^\infty(B(0, 1/2))$), and set
$$\eta := \partial_x \theta \in C_c^\infty(B(0, 1)), \qquad \psi := \partial_x^m \eta = \partial_x^{m+1} \theta \in C_c^\infty(B(0, 1)).$$
Because $\theta \not\equiv 0$ is real-valued and compactly supported, repeated integration in $x$ from $-\infty$ shows $\psi \not\equiv 0$ is real-valued, so
$$I_0 := \int_{B(0, 1)} \psi(u)^2 \, dA(u) = \int_{B(0, 1)} |\psi(u)|^2 \, dA(u) > 0.$$

For each integer $k \ge 3$, define:
$$z_k := 1 - 2^{-k} \in (0, 1), \qquad \nu_k := \nu(z_k) = 1 - z_k^2 = 2^{-k}(2 - 2^{-k}),$$
$$\epsilon_k := \frac{1}{16 k}, \qquad r_k := \epsilon_k \nu_k, \qquad \tilde r_k := \frac{1}{4} 2^{-k},$$
and the Euclidean disks $B_k := B(z_k, r_k)$ and $\widetilde B_k := B(z_k, \tilde r_k)$.

**Step I.1 (Geometry and weight comparability).** For all $k \ge 3$:
- $\frac{15}{8} 2^{-k} \le \nu_k < 2 \cdot 2^{-k}$ and $\epsilon_k \le \frac{1}{48}$, hence $r_k < \frac{1}{24} 2^{-k} < \frac{1}{4} 2^{-k} = \tilde r_k$, so $B_k \Subset \widetilde B_k$ and $r_k / \tilde r_k < 8 \epsilon_k$.
- $|z_k| + \tilde r_k = 1 - \frac{3}{4} 2^{-k} < 1$, so $\widetilde B_k \subset \mathbb{D}$.
- $|z_{k+1} - z_k| = 2^{-(k+1)} = \frac{1}{2} 2^{-k} > \frac{3}{8} 2^{-k} = \tilde r_k + \tilde r_{k+1}$, so the disks $\{\widetilde B_k\}_{k \ge 3}$ (and hence $\{B_k\}_{k \ge 3}$) are pairwise disjoint.
- For every $z \in B_k$, $|z - z_k| < r_k < \frac{1}{24} 2^{-k}$, giving $1 - |z| \in [\frac{23}{24} 2^{-k}, \frac{25}{24} 2^{-k}]$ and $1 + |z| \in [2 - \frac{25}{24} 2^{-k}, 2] \subset [\frac{359}{192}, 2]$. Hence
  $$\frac{4}{5} \nu_k < \frac{8257}{9216} \nu_k \le \nu(z) \le \frac{10}{9} \nu_k < \frac{6}{5} \nu_k \qquad (\forall z \in B_k).$$

**Step I.2 (Definition and regularity of $a$).** Define
$$b(z) := \sum_{k=3}^\infty \nu_k^m \, \psi\!\left(\frac{z - z_k}{r_k}\right), \qquad a(z) := (-1)^m \partial_x^m b(z) = \sum_{k=3}^\infty (-1)^m \epsilon_k^{-m} (\partial_x^m \psi)\!\left(\frac{z - z_k}{r_k}\right).$$
Since the supports $B_k$ are pairwise disjoint and locally finite in $\mathbb{D}$ ($z_k - r_k \to 1^-$), $b, a \in C^\infty(\mathbb{D})$. On $B_k$,
$$\nu(z)^{-m} |b(z)| \le \left(\frac{5}{4}\right)^m \|\psi\|_\infty,$$
and $b \equiv 0$ outside $E := \bigcup_{k \ge 3} B_k$, so $b \in L^\infty_{\nu^{-m}}(\mathbb{D})$ and $a \in W_\nu^{-m,\infty}(\mathbb{D})$. Moreover,
$$\int_{\mathbb{D}} |a(z)|\,dA(z) = \sum_{k=3}^\infty \epsilon_k^{-m} r_k^2 \|\partial_x^m \psi\|_{L^1(B(0,1), dA)} = \|\partial_x^m \psi\|_{L^1} \sum_{k=3}^\infty \epsilon_k^{2-m} \nu_k^2 \le 4 \|\partial_x^m \psi\|_{L^1} \sum_{k=3}^\infty (16 k)^{m} 4^{-k} < \infty,$$
so $a \in C^\infty(\mathbb{D}) \cap L^1(\mathbb{D}) \cap W_\nu^{-m,\infty}(\mathbb{D})$.

*(Explicit order-$(m+1)$ vanishing representation: $a = (-1)^{m+1} \partial_x^{m+1} b_{m+1}$ where $b_{m+1}(z) := -\sum_{k=3}^\infty \nu_k^m r_k (\partial_x^m \theta)\!\left(\frac{z-z_k}{r_k}\right)$ satisfies $\nu(z)^{-(m+1)} |b_{m+1}(z)| \le (5/4)^{m+1} \epsilon_k \|\partial_x^m \theta\|_\infty \to 0$ on $B_k$.)*

**Step I.3 (Proof that $\tilde a(z) \to 0$ as $|z| \to 1^-$).** Integrating by parts $m$ times on each compactly supported $B_k$ gives
$$\tilde a(z) = \langle |k_z|^2, a \rangle = \int_E \partial_x^m\!\big(|k_z(w)|^2\big) \, b(w)\,dA(w).$$
Since $\partial_x = \partial_w + \partial_{\bar w}$ and $|k_z(w)|^2 = (1-|z|^2)^2 (1-\bar z w)^{-2} (1-z\bar w)^{-2}$, the Leibniz rule yields
$$\partial_x^m\!\big(|k_z(w)|^2\big) = (1-|z|^2)^2 \sum_{j=0}^m \binom{m}{j} \frac{(j+1)!\,\bar z^j}{(1-\bar z w)^{2+j}} \cdot \frac{(m-j+1)!\,z^{m-j}}{(1-z\bar w)^{2+m-j}}.$$
Using $\sum_{j=0}^m \binom{m}{j}(j+1)!(m-j+1)! = m!\binom{m+3}{3} = \frac{(m+3)!}{6}$ and $|1 - \bar z w| \ge 1 - |w| \ge \frac{1}{2}\nu(w)$, we obtain for all $z, w \in \mathbb{D}$:
$$\left|\partial_x^m\!\big(|k_z(w)|^2\big)\right| \le \frac{(m+3)!}{6}\, |1 - \bar z w|^{-m} |k_z(w)|^2 \le 2^m \frac{(m+3)!}{6}\, \nu(w)^{-m} |k_z(w)|^2.$$
Multiplying by $|b(w)| \le (5/4)^m \|\psi\|_\infty \nu(w)^m \mathbf{1}_E(w)$ gives, with $C_m := (5/2)^m \frac{(m+3)!}{6} \|\psi\|_\infty$,
$$|\tilde a(z)| \le C_m \sum_{k=3}^\infty \int_{B_k} |k_z(w)|^2\,dA(w).$$

Now establish a uniform Harnack comparison on each $\widetilde B_k$: for any $w_1, w_2 \in \widetilde B_k$ and any $z \in \mathbb{D}$,
$$|w_1 - w_2| \le 2 \tilde r_k = \frac{1}{2} 2^{-k}, \qquad |1 - \bar z w_1| \ge 1 - |w_1| \ge 1 - (|z_k| + \tilde r_k) = \frac{3}{4} 2^{-k},$$
so $|1 - \bar z w_2| \le |1 - \bar z w_1| + |w_1 - w_2| \le \left(1 + \frac{2}{3}\right)|1 - \bar z w_1| = \frac{5}{3} |1 - \bar z w_1|$. Dividing yields $|1 - \bar z w_1|^{-4} \le (5/3)^4 |1 - \bar z w_2|^{-4}$, and hence $|k_z(w_1)|^2 \le (5/3)^4 |k_z(w_2)|^2$ for all $w_1, w_2 \in \widetilde B_k$. Integrating over $w_1 \in B_k$ and averaging over $w_2 \in \widetilde B_k$ gives
$$\int_{B_k} |k_z(w)|^2\,dA(w) \le \left(\frac{5}{3}\right)^4 \frac{r_k^2}{\tilde r_k^2} \int_{\widetilde B_k} |k_z(w)|^2\,dA(w) \le \left(\frac{5}{3}\right)^4 64\,\epsilon_k^2 \int_{\widetilde B_k} |k_z(w)|^2\,dA(w).$$

Fix $\delta > 0$ and choose $N \ge 3$ so that $C_m (5/3)^4 64\,\epsilon_N^2 < \delta / 2$. Since $\{\widetilde B_k\}_{k > N}$ are pairwise disjoint in $\mathbb{D}$ and $\int_{\mathbb{D}} |k_z|^2\,dA = 1$,
$$C_m \sum_{k > N} \int_{B_k} |k_z(w)|^2\,dA(w) \le C_m \left(\frac{5}{3}\right)^4 64\,\epsilon_N^2 \sum_{k > N} \int_{\widetilde B_k} |k_z(w)|^2\,dA(w) < \frac{\delta}{2}$$
uniformly for all $z \in \mathbb{D}$. Meanwhile, $K_N := \bigcup_{k=3}^N \overline{B_k}$ is compact in $\mathbb{D}$ at distance $d_N := 1 - \max_{w \in K_N} |w| > 0$ from $\partial\mathbb{D}$, so $|k_z(w)|^2 \le (1 - |z|^2)^2 / d_N^4 \to 0$ uniformly on $K_N$ as $|z| \to 1^-$. Hence the finite sum $C_m \sum_{k=3}^N \int_{B_k} |k_z|^2\,dA < \delta / 2$ for $|z|$ sufficiently close to $1$. Thus $\lim_{|z|\to 1^-} \tilde a(z) = 0$.

**Step I.4 (Non-existence of any vanishing order-$m$ representation).** Suppose for contradiction that $a = \sum_{|\alpha|\le m} (-1)^{|\alpha|} D^\alpha \tilde b_\alpha$ with
$$\omega(r) := \max_{|\alpha|\le m} \mathrm{ess\,sup}_{r < |z| < 1} \nu(z)^{-|\alpha|} |\tilde b_\alpha(z)| \longrightarrow 0 \qquad \text{as } r \to 1^-.$$
For each $k \ge 3$, define the real-valued test function $\Phi_k \in C_c^\infty(B_k)$ by
$$\Phi_k(z) := \nu_k^{-m} r_k^{m-2} \eta\!\left(\frac{z - z_k}{r_k}\right).$$
Since $\partial_x^m \Phi_k(z) = \nu_k^{-m} r_k^{-2} \psi((z - z_k)/r_k)$ and $b(z) = \nu_k^m \psi((z-z_k)/r_k)$ on $B_k$ with $\psi$ real-valued, substituting $u = (z - z_k)/r_k$ ($dA(z) = r_k^2\,dA(u)$) gives
$$\langle \Phi_k, a \rangle = \int_{B_k} (\partial_x^m \Phi_k)(z)\, b(z)\,dA(z) = \int_{B_k} r_k^{-2} \psi\!\left(\frac{z-z_k}{r_k}\right)^2 dA(z) = \int_{B(0, 1)} \psi(u)^2\,dA(u) = I_0 > 0,$$
independent of $k$.

On the other hand, for every multi-index $|\alpha| \le m$, using $\nu(z) \le \frac{6}{5}\nu_k$ on $B_k$ and $r_k = \epsilon_k \nu_k$:
$$\int_{B_k} |D^\alpha \Phi_k(z)| \nu(z)^{|\alpha|}\,dA(z) \le \left(\frac{6}{5}\right)^{|\alpha|} \nu_k^{|\alpha|} \cdot \nu_k^{-m} r_k^{m - 2 - |\alpha|} \cdot r_k^2 \int_{B(0,1)} |D^\alpha \eta(u)|\,dA(u) = \left(\frac{6}{5}\right)^{|\alpha|} \epsilon_k^{m - |\alpha|} \|D^\alpha \eta\|_{L^1(B(0,1))}.$$
Because $\epsilon_k \le 1$ and $m - |\alpha| \ge 0$, we have $\epsilon_k^{m - |\alpha|} \le 1$ for every $|\alpha| \le m$, hence
$$\|\Phi_k; W_\nu^{m,1}\| \le M_\eta := \left(\frac{6}{5}\right)^m \sum_{|\alpha|\le m} \|D^\alpha \eta\|_{L^1(B(0,1))} < \infty \qquad (\forall k \ge 3).$$
Since $\mathrm{supp}(\Phi_k) \subset B_k \subset \{|z| > \rho_k\}$ where $\rho_k := z_k - r_k \to 1^-$, pairing $\Phi_k$ with the assumed representation gives
$$0 < I_0 = |\langle \Phi_k, a \rangle| = \left|\sum_{|\alpha|\le m} \int_{B_k} (D^\alpha \Phi_k)(z)\,\tilde b_\alpha(z)\,dA(z)\right| \le \omega(\rho_k) \|\Phi_k; W_\nu^{m,1}\| \le M_\eta\,\omega(\rho_k) \longrightarrow 0,$$
a contradiction. This proves Part I. $\blacksquare$

---

### Proof of Part II (Affirmative Representation at Sharp Order $m+1$)

#### Lemma 1 (Density of $C_c^\infty(\mathbb{D})$, separability, and isometric duality)
For every $m \in \mathbb{N}_0$, $C_c^\infty(\mathbb{D})$ is dense in $W_\nu^{m,1}(\mathbb{D})$, $W_\nu^{m,1}(\mathbb{D})$ is separable, and $(W_\nu^{m,1}(\mathbb{D}))^*$ is isometrically isomorphic to $W_\nu^{-m,\infty}(\mathbb{D})$.

*Proof.* Fix $\zeta \in C^\infty(\mathbb{R})$ with $0 \le \zeta \le 1$, $\zeta(t) = 0$ for $t \le 1$, and $\zeta(t) = 1$ for $t \ge 2$. For $\delta \in (0, 1/4)$, set $\chi_\delta(z) := \zeta((1 - |z|)/\delta) \in C_c^\infty(\mathbb{D})$. On $A_\delta := \{\delta \le 1 - |z| \le 2\delta\}$ where $\nabla\chi_\delta \ne 0$, we have $\nu(z) = (1-|z|)(1+|z|) \le 4\delta$ and $|D^\gamma \chi_\delta(z)| \le C_\gamma \delta^{-|\gamma|} \le 4^{|\gamma|} C_\gamma \nu(z)^{-|\gamma|}$, while $0 \le 1 - \chi_\delta \le \mathbf{1}_{1-|z|\le 2\delta}$. For any $f \in W_\nu^{m,1}(\mathbb{D})$ and $|\alpha| \le m$, the Leibniz rule gives
$$\int_{\mathbb{D}} \nu^{|\alpha|} |D^\alpha(f - \chi_\delta f)|\,dA \le \int_{1-|z|\le 2\delta} \nu^{|\alpha|} |D^\alpha f|\,dA + \sum_{0 < \gamma \le \alpha} \binom{\alpha}{\gamma} 4^{|\gamma|} C_\gamma \int_{A_\delta} \nu^{|\alpha|-|\gamma|} |D^{\alpha-\gamma} f|\,dA \longrightarrow 0$$
as $\delta \to 0^+$ by dominated convergence. Standard mollification of $\chi_\delta f$ yields approximations in $C_c^\infty(\mathbb{D})$.

Consider the isometric linear map $J : W_\nu^{m,1}(\mathbb{D}) \hookrightarrow X := \big(\bigoplus_{|\alpha|\le m} L^1(\mathbb{D}, \nu^{|\alpha|} dA)\big)_{\ell^1}$ defined by $J(f) = (D^\alpha f)_{|\alpha|\le m}$. Because $\nu$ is strictly positive on every compact subset of $\mathbb{D}$, convergence in $X$ implies convergence in $L^1_{\mathrm{loc}}(\mathbb{D})$ for each component, which preserves weak derivatives; hence $J(W_\nu^{m,1}(\mathbb{D}))$ is a closed subspace of the separable Banach space $X$, so $W_\nu^{m,1}(\mathbb{D})$ is separable. The dual of the finite $\ell^1$-sum $X$ is the $\ell^\infty$-sum $X^* = \big(\bigoplus_{|\alpha|\le m} L^\infty(\mathbb{D})\big)_{\ell^\infty}$ under the pairing $((g_\alpha), (h_\alpha)) \mapsto \sum_{|\alpha|\le m} \int_{\mathbb{D}} g_\alpha h_\alpha \nu^{|\alpha|}\,dA$. By Hahn–Banach, every $\Lambda \in (W_\nu^{m,1}(\mathbb{D}))^*$ extends norm-preservingly to $(h_\alpha) \in X^*$ with $\max_{|\alpha|\le m} \|h_\alpha\|_{L^\infty(\mathbb{D})} = \|\Lambda\|$. Setting $b_\alpha := \nu^{|\alpha|} h_\alpha$ yields the isometric identification $(W_\nu^{m,1}(\mathbb{D}))^* \cong W_\nu^{-m,\infty}(\mathbb{D})$. $\square$

#### Lemma 2 (Uniform Möbius covariance of $W_\nu^{m,1}$ and $W_\nu^{-m,\infty}$)
For $z \in \mathbb{D}$ and $f \in W_\nu^{m,1}(\mathbb{D})$, define $(U_z f)(w) := f(\varphi_z(w)) |\varphi_z'(w)|^2$. Then $U_z = U_z^{-1}$ is a bounded linear isomorphism of $W_\nu^{m,1}(\mathbb{D})$ with
$$\sup_{z \in \mathbb{D}} \|U_z : W_\nu^{m,1}(\mathbb{D}) \to W_\nu^{m,1}(\mathbb{D})\| \le C_m < \infty.$$
Consequently, the dual action $\langle f, a \circ \varphi_z \rangle := \langle U_z f, a \rangle$ satisfies $\|a \circ \varphi_z; W_\nu^{-m,\infty}\| \le C_m \|a; W_\nu^{-m,\infty}\|$ uniformly in $z \in \mathbb{D}$.

*Proof.* First let $f \in C_c^\infty(\mathbb{D})$. Since $\varphi_z$ is holomorphic on $\mathbb{D}$ with $\varphi_z'(w) = \frac{|z|^2 - 1}{(1-\bar z w)^2}$, induction on $r \ge 1$ gives
$$\varphi_z^{(r)}(w) = r!\left(\frac{\bar z}{1 - \bar z w}\right)^{r-1} \varphi_z'(w).$$
Because $|1 - \bar z w| \ge 1 - |w| \ge \frac{1}{2}\nu(w)$, we have for all $r \ge 1$ and $z, w \in \mathbb{D}$:
$$\left|\varphi_z^{(r)}(w)\right| \le r!\,2^{r-1}\,\nu(w)^{-(r-1)} |\varphi_z'(w)|, \qquad \left|\partial_w^p \partial_{\bar w}^q \big(|\varphi_z'(w)|^2\big)\right| = |\varphi_z^{(p+1)}(w)\,\overline{\varphi_z^{(q+1)}(w)}| \le C_{p,q}\,\nu(w)^{-(p+q)} |\varphi_z'(w)|^2.$$
Expressing real derivatives $D^\alpha$ as linear combinations of Wirtinger derivatives $\partial_w^p \partial_{\bar w}^q$ ($p+q=|\alpha|$) and applying the Leibniz and Faà di Bruno rules to $U_z f(w) = f(\varphi_z(w)) |\varphi_z'(w)|^2$ gives
$$D^\alpha_w (U_z f)(w) = \sum_{|\beta| \le |\alpha|} (D^\beta f)(\varphi_z(w)) \, P_{z, \alpha, \beta}(w),$$
where each smooth coefficient $P_{z, \alpha, \beta}(w)$ is a finite sum of products of $|\beta|$ derivatives of $\varphi_z, \overline{\varphi_z}$ of orders $r_1, \dots, r_{|\beta|} \ge 1$ and one derivative of $|\varphi_z'|^2$ of order $s \ge 0$ satisfying $\sum_{i=1}^{|\beta|} r_i + s = |\alpha|$, hence $\sum_{i=1}^{|\beta|} (r_i - 1) + s = |\alpha| - |\beta|$. Using $\nu(\varphi_z(w)) = \nu(w) |\varphi_z'(w)|$,
$$\nu(w)^{|\alpha|} |P_{z, \alpha, \beta}(w)| \le C_{\alpha, \beta} \, \nu(w)^{|\alpha|} \cdot \nu(w)^{-(|\alpha| - |\beta|)} |\varphi_z'(w)|^{|\beta| + 2} = C_{\alpha, \beta} \, \nu(\varphi_z(w))^{|\beta|} |\varphi_z'(w)|^2.$$
Integrating over $w \in \mathbb{D}$ and substituting $u = \varphi_z(w)$ ($dA(u) = |\varphi_z'(w)|^2 dA(w)$) yields
$$\|U_z f; W_\nu^{m,1}\| \le C_m \sum_{|\beta| \le m} \int_{\mathbb{D}} \nu(u)^{|\beta|} |D^\beta f(u)|\,dA(u) = C_m \|f; W_\nu^{m,1}\|.$$
Since $C_c^\infty(\mathbb{D})$ is dense in $W_\nu^{m,1}(\mathbb{D})$ (Lemma 1) and $U_z$ is continuous on $L^1(\mathbb{D})$ (in fact an $L^1$ isometry), $U_z$ extends to a bounded linear operator on $W_\nu^{m,1}(\mathbb{D})$ with the same norm bound $C_m$, coinciding with $f \mapsto (f \circ \varphi_z)|\varphi_z'|^2$ a.e. Finally, $(U_z^2 f)(u) = f(\varphi_z(\varphi_z(u))) |\varphi_z'(\varphi_z(u)) \varphi_z'(u)|^2 = f(u)$ because $\varphi_z \circ \varphi_z = \mathrm{id}_{\mathbb{D}}$, so $U_z^{-1} = U_z$. Dualizing gives $\|a \circ \varphi_z; W_\nu^{-m,\infty}\| \le C_m \|a; W_\nu^{-m,\infty}\|$. $\square$

#### Lemma 3 (Injectivity of the distributional Berezin transform on $W_\nu^{-m,\infty}(\mathbb{D})$)
If $a_\infty \in W_\nu^{-m,\infty}(\mathbb{D})$ satisfies $\widetilde{a_\infty}(w) = 0$ for all $w \in \mathbb{D}$, then $a_\infty = 0$ in $W_\nu^{-m,\infty}(\mathbb{D})$.

*Proof.* Since $|k_w(\zeta)|^2 = (1-|w|^2)^2 (1 - \bar w \zeta)^{-2} (1 - w \bar\zeta)^{-2}$ and $1 - |w|^2 > 0$, we have $\langle (1-\bar w \zeta)^{-2}(1 - w \bar\zeta)^{-2}, a_\infty \rangle = 0$ for all $w \in \mathbb{D}$. For $(u, v) \in \mathbb{D} \times \mathbb{D}$, expand
$$\frac{1}{(1 - u\zeta)^2 (1 - v\bar\zeta)^2} = \sum_{j, k = 0}^\infty (j+1)(k+1)\, u^j v^k \, \zeta^j \bar\zeta^k.$$
For every $|\alpha| \le m$, $|D^\alpha(\zeta^j \bar\zeta^k)| \le C_m (j + k + 1)^m$ on $\mathbb{D}$, so $\|\zeta^j \bar\zeta^k; W_\nu^{m,1}\| \le C_m' (j + k + 1)^m$. Hence for fixed $(u, v) \in \mathbb{D} \times \mathbb{D}$ the series converges absolutely in $W_\nu^{m,1}(\mathbb{D})$, and
$$G(u, v) := \left\langle \frac{1}{(1 - u\zeta)^2 (1 - v\bar\zeta)^2}, a_\infty \right\rangle = \sum_{j, k = 0}^\infty (j+1)(k+1) \langle \zeta^j \bar\zeta^k, a_\infty \rangle \, u^j v^k$$
converges absolutely on $\mathbb{D} \times \mathbb{D}$. Setting $u = r e^{-i\theta}, v = r e^{i\theta}$ ($r \in (0, 1)$, $\theta \in [0, 2\pi]$) gives
$$0 = G(r e^{-i\theta}, r e^{i\theta}) = \sum_{n \in \mathbb{Z}} \left( \sum_{\substack{j, k \ge 0 \\ k - j = n}} (j+1)(k+1) \langle \zeta^j \bar\zeta^k, a_\infty \rangle \, r^{j+k} \right) e^{i n \theta}.$$
By uniqueness of Fourier coefficients in $\theta$ and power series coefficients in $r$, $\langle \zeta^j \bar\zeta^k, a_\infty \rangle = 0$ for all $j, k \ge 0$. Hence $\langle P, a_\infty \rangle = 0$ for every polynomial $P(x, y)$. Given any $\phi \in C_c^\infty(\mathbb{D})$, extend $\phi$ by $0$ outside $\mathbb{D}$ to a $C^\infty$ function on $[-1, 1]^2$; the $C^m$-Weierstrass approximation theorem on $[-1, 1]^2$ produces polynomials $P_n(x, y)$ with $\|P_n - \phi\|_{C^m(\overline{\mathbb{D}})} \to 0$, whence $\|P_n - \phi; W_\nu^{m,1}\| \to 0$, so $\langle \phi, a_\infty \rangle = \lim_{n\to\infty} \langle P_n, a_\infty \rangle = 0$. By Lemma 1, $a_\infty = 0$ in $W_\nu^{-m,\infty}(\mathbb{D})$. $\square$

#### Lemma 4 (Weak-$*$ vanishing of Möbius orbits)
If $a \in W_\nu^{-m,\infty}(\mathbb{D})$ satisfies $\lim_{|z|\to 1^-} \tilde a(z) = 0$, then
$$a \circ \varphi_z \xrightarrow{\ w^*\ } 0 \quad \text{in } W_\nu^{-m,\infty}(\mathbb{D}) = (W_\nu^{m,1}(\mathbb{D}))^* \qquad \text{as } |z| \to 1^-.$$

*Proof.* Let $z_n \in \mathbb{D}$ be any sequence with $|z_n| \to 1^-$. By Lemma 2, $(a \circ \varphi_{z_n})$ is bounded in $(W_\nu^{m,1}(\mathbb{D}))^*$. Since $W_\nu^{m,1}(\mathbb{D})$ is separable (Lemma 1), Banach–Alaoglu gives sequential weak-$*$ precompactness: every subsequence has a further subsequence $a \circ \varphi_{z_{n_k}} \rightharpoonup^* a_\infty \in W_\nu^{-m,\infty}(\mathbb{D})$. For any fixed $w \in \mathbb{D}$, $|k_w|^2 \in C^\infty(\overline{\mathbb{D}}) \subset W_\nu^{m,1}(\mathbb{D})$, and direct algebraic verification yields
$$U_z(|k_w|^2)(\zeta) = |k_w(\varphi_z(\zeta))|^2 |\varphi_z'(\zeta)|^2 = \frac{(1-|w|^2)^2 (1-|z|^2)^2}{|1 - z\bar w|^4 |1 - \overline{\varphi_z(w)}\zeta|^4} = |k_{\varphi_z(w)}(\zeta)|^2.$$
Therefore
$$\widetilde{a_\infty}(w) = \langle |k_w|^2, a_\infty \rangle = \lim_{k \to \infty} \langle |k_w|^2, a \circ \varphi_{z_{n_k}} \rangle = \lim_{k \to \infty} \langle |k_{\varphi_{z_{n_k}}(w)}|^2, a \rangle = \lim_{k \to \infty} \tilde a(\varphi_{z_{n_k}}(w)) = 0,$$
because $|\varphi_{z_{n_k}}(w)| \to 1^-$ as $|z_{n_k}| \to 1^-$ for fixed $w \in \mathbb{D}$. By Lemma 3, $a_\infty = 0$. Since $0$ is the unique weak-$*$ cluster point of every subsequence, $a \circ \varphi_z \rightharpoonup^* 0$ as $|z| \to 1^-$. $\square$

#### Lemma 5 (Compact embedding $W_0^{m+1,1}(B) \hookrightarrow\hookrightarrow W_\nu^{m,1}(\mathbb{D})$ and local norm vanishing)
Let $B := B(0, 3/4) \subset \mathbb{D}$, and let $W_0^{m+1,1}(B)$ be the closure of $C_c^\infty(B)$ under the unweighted norm $\|f\|_{W^{m+1,1}(B)} = \sum_{|\alpha|\le m+1} \int_B |D^\alpha f|\,dA$. Then:
1. The extension-by-zero inclusion $W_0^{m+1,1}(B) \hookrightarrow W_\nu^{m,1}(\mathbb{D})$ is **compact**.
2. For any $a \in W_\nu^{-m,\infty}(\mathbb{D})$ with $\tilde a(z) \to 0$ as $|z| \to 1^-$,
   $$\varepsilon(z) := \sup_{\substack{f \in C_c^\infty(B) \\ \|f\|_{W^{m+1,1}(B)} \le 1}} |\langle f, a \circ \varphi_z \rangle| \longrightarrow 0 \qquad \text{as } |z| \to 1^-,$$
   and $\sup_{z \in \mathbb{D}} \varepsilon(z) \le M := \sup_{z \in \mathbb{D}} \|a \circ \varphi_z; W_\nu^{-m,\infty}\| < \infty$.

*Proof.* First show compactness of the extension-by-zero embedding $E_0 : W_0^{1,1}(B) \hookrightarrow L^1(\mathbb{R}^2)$ (and hence of $W_0^{1,1}(B) \hookrightarrow L^1(B)$ by restricting to $B$). By definition of $W_0^{1,1}(B)$, extension by zero $E_0$ maps $C_c^\infty(B)$ isometrically into $W^{1,1}(\mathbb{R}^2)$ and therefore extends isometrically to $W_0^{1,1}(B) \to W^{1,1}(\mathbb{R}^2)$ with support in $\overline{B}$. For $f \in C_c^\infty(B)$ and $h \in \mathbb{R}^2$, $(E_0 f)(x+h) - (E_0 f)(x) = \int_0^1 \nabla(E_0 f)(x+th)\cdot h\,dt$ gives $\|(E_0 f)(\cdot + h) - E_0 f\|_{L^1(\mathbb{R}^2)} \le |h| \|\nabla f\|_{L^1(B)}$. Let $\rho_\delta(x) = \delta^{-2}\rho(x/\delta)$ ($\delta \in (0, 1/8)$) be a smooth mollifier supported in $B(0, \delta)$. Setting $S_\delta(f) := (E_0 f) * \rho_\delta \in L^1(\mathbb{R}^2)$ yields $\|S_\delta(f) - E_0 f\|_{L^1(\mathbb{R}^2)} \le \delta \|\nabla f\|_{L^1(B)}$ for all $f \in W_0^{1,1}(B)$ by density. For each fixed $\delta \in (0, 1/8)$, $S_\delta$ maps the unit ball of $W_0^{1,1}(B)$ into functions supported in $\overline{B(0, 7/8)}$ with $\|S_\delta f\|_\infty \le \|\rho_\delta\|_\infty \|f\|_{L^1(B)}$ and $\|\nabla(S_\delta f)\|_\infty \le \|\nabla\rho_\delta\|_\infty \|f\|_{L^1(B)}$, which is precompact in $C(\overline{B(0, 7/8)}) \hookrightarrow L^1(\mathbb{R}^2)$ by Arzelà–Ascoli. Hence each $S_\delta : W_0^{1,1}(B) \to L^1(\mathbb{R}^2)$ is compact, and $\|S_\delta - E_0\| \le \delta \to 0$ implies $E_0 : W_0^{1,1}(B) \to L^1(\mathbb{R}^2)$—and thus the restriction $W_0^{1,1}(B) \hookrightarrow L^1(B)$—is compact.

For $f \in W_0^{m+1,1}(B)$ and every $|\alpha| \le m$, we have $D^\alpha f \in W_0^{1,1}(B)$ with $\|D^\alpha f\|_{W^{1,1}(B)} \le \|f\|_{W^{m+1,1}(B)}$, so applying compactness componentwise proves $W_0^{m+1,1}(B) \hookrightarrow W_0^{m,1}(B)$ is compact. Because $\nu(w) \in [7/16, 1]$ on $B$, the unweighted norm on $W_0^{m,1}(B)$ is equivalent to $\|\cdot; W_\nu^{m,1}\|$, proving (1).

For (2), let $\mathcal{K} := \{f \in C_c^\infty(B) : \|f\|_{W^{m+1,1}(B)} \le 1\}$, which is precompact in $W_\nu^{m,1}(\mathbb{D})$ by (1) and satisfies $\|f; W_\nu^{m,1}\| \le \|f\|_{W^{m+1,1}(B)} \le 1$ since $\nu \le 1$, whence $\varepsilon(z) \le M := \sup_{w \in \mathbb{D}} \|a \circ \varphi_w; W_\nu^{-m,\infty}\| < \infty$ (Lemma 2). Given $\eta > 0$, cover $\mathcal{K}$ by finitely many $W_\nu^{m,1}$-balls of radius $\eta / (2M + 1)$ centered at $g_1, \dots, g_N \in W_\nu^{m,1}(\mathbb{D})$. By Lemma 4, there exists $r_0 \in (0, 1)$ such that $|\langle g_j, a \circ \varphi_z \rangle| < \eta / 2$ for all $j = 1, \dots, N$ and $|z| > r_0$. Then for every $f \in \mathcal{K}$ and $|z| > r_0$, choosing $j$ with $\|f - g_j; W_\nu^{m,1}\| < \eta/(2M+1)$ gives
$$|\langle f, a \circ \varphi_z \rangle| \le |\langle g_j, a \circ \varphi_z \rangle| + M \|f - g_j; W_\nu^{m,1}\| < \frac{\eta}{2} + \frac{\eta}{2} = \eta.$$
Thus $\varepsilon(z) \to 0$ as $|z| \to 1^-$. $\square$

#### Lemma 6 (Hyperbolic partition of unity)
There exists a countable set $\{z_j\}_{j=1}^\infty \subset \mathbb{D}$ and functions $\chi_j \in C_c^\infty(D_{z_j})$ on the pseudohyperbolic balls $D_{z_j} := \varphi_{z_j}(B(0, 3/4)) = \{u \in \mathbb{D} : \rho(u, z_j) < 3/4\}$ ($\rho(u, z) = |\varphi_z(u)|$) such that:
1. $\{D_{z_j}\}$ is locally finite on $\mathbb{D}$, $\sum_{j=1}^\infty \chi_j(u) = 1$ for all $u \in \mathbb{D}$, and every $u \in \mathbb{D}$ belongs to at most $N_0 \le 112$ of the balls $D_{z_j}$;
2. $\frac{7}{64} \nu(u) < \nu(z_j) < \frac{64}{7} \nu(u)$ whenever $u \in D_{z_j}$;
3. $|D^\gamma \chi_j(u)| \le K_{m,\gamma} \, \nu(u)^{-|\gamma|} \mathbf{1}_{D_{z_j}}(u)$ for all $|\gamma| \le m+1$ and $u \in \mathbb{D}$.

*Proof.* By Zorn's lemma, choose a maximal $\frac{1}{4}$-separated subset $\{z_j\}$ of $(\mathbb{D}, \rho)$ ($\rho(z_j, z_k) \ge \frac{1}{4}$ for $j \ne k$). The balls $B_\rho(z_j, 1/8)$ are pairwise disjoint open sets in $\mathbb{D}$, so the index set is countable; by maximality, $\{B_\rho(z_j, 1/2)\}$ covers $\mathbb{D}$.

For (2), if $u \in D_{z_j}$, then $\frac{7}{16} < 1 - |\varphi_{z_j}(u)|^2 = \frac{\nu(z_j)\nu(u)}{|1 - \bar z_j u|^2}$. Since $|1 - \bar z_j u| \ge 1 - |z_j| \ge \frac{1}{2}\nu(z_j)$, we get $\frac{7}{16} < \frac{4\nu(u)}{\nu(z_j)}$, i.e., $\nu(z_j) < \frac{64}{7}\nu(u)$; by symmetry $\nu(u) < \frac{64}{7}\nu(z_j)$. In particular, if $K \subset \mathbb{D}$ is compact with $\delta_K := \min_{u \in K} \nu(u) > 0$, then every $z_j$ with $D_{z_j} \cap K \ne \emptyset$ satisfies $\nu(z_j) > \frac{7}{64}\delta_K$, so all such $z_j$ lie in a single compact subset of $\mathbb{D}$; since the disjoint balls $B_\rho(z_j, 1/8)$ have hyperbolic area $\lambda(B_\rho(0, 1/8)) = 1/63$ and any compact subset of $\mathbb{D}$ has finite hyperbolic area, only finitely many $D_{z_j}$ meet $K$. Thus $\{D_{z_j}\}$ is locally finite on $\mathbb{D}$.

For the pointwise multiplicity bound in (1), if $u \in D_{z_j}$, then for any $w \in B_\rho(z_j, 1/8)$ the strong triangle inequality for $\rho$ yields
$$\rho(u, w) \le \frac{\rho(u, z_j) + \rho(z_j, w)}{1 + \rho(u, z_j)\rho(z_j, w)} < \frac{3/4 + 1/8}{1 + (3/4)(1/8)} = \frac{4}{5},$$
so $B_\rho(z_j, 1/8) \subset B_\rho(u, 4/5)$. Comparing Möbius-invariant hyperbolic areas $d\lambda(w) = \nu(w)^{-2} dA(w)$ (for which $\lambda(B_\rho(z, R)) = \frac{R^2}{1-R^2}$) gives
$$\#\{j : u \in D_{z_j}\} \le \frac{\lambda(B_\rho(u, 4/5))}{\lambda(B_\rho(0, 1/8))} = \frac{(16/25)/(9/25)}{(1/64)/(63/64)} = 112.$$

For (3), fix $\eta_0 \in C_c^\infty(B(0, 3/4))$ with $0 \le \eta_0 \le 1$ and $\eta_0 \equiv 1$ on $B(0, 1/2)$, and set $\tilde\chi_j(u) := \eta_0(\varphi_{z_j}(u)) \in C_c^\infty(D_{z_j})$. On $D_{z_j}$, $|\varphi_{z_j}'(u)| = \nu(\varphi_{z_j}(u))/\nu(u) \le \nu(u)^{-1}$ and $|\varphi_{z_j}^{(r)}(u)| \le r!\,2^{r-1}\nu(u)^{-(r-1)}|\varphi_{z_j}'(u)| \le r!\,2^{r-1}\nu(u)^{-r}$. By Faà di Bruno, $|D^\gamma \tilde\chi_j(u)| \le C_\gamma \nu(u)^{-|\gamma|} \mathbf{1}_{D_{z_j}}(u)$. By local finiteness, $S(u) := \sum_k \tilde\chi_k(u)$ is $C^\infty$ on $\mathbb{D}$ and can be differentiated term-by-term, with $1 \le S(u) \le 112$ and $|D^\gamma S(u)| \le 112\,C_\gamma \nu(u)^{-|\gamma|}$. Setting $\chi_j := \tilde\chi_j / S$ yields (1) and (3) by the quotient and Leibniz rules. $\square$

#### Completion of the Proof of Part II

Let $a \in W_\nu^{-m,\infty}(\mathbb{D})$ satisfy $\lim_{|z|\to 1^-} \tilde a(z) = 0$.

1. **Local Hahn–Banach representation on $B = B(0, 3/4)$:** For each $j \ge 1$, Lemma 5 gives $a \circ \varphi_{z_j} \in (W_0^{m+1,1}(B))^*$ with operator norm $\varepsilon(z_j) \to 0$ as $|z_j| \to 1^-$ and $\varepsilon(z_j) \le M$. Embedding $W_0^{m+1,1}(B) \hookrightarrow \big(\bigoplus_{|\alpha|\le m+1} L^1(B)\big)_{\ell^1}$ isometrically via $f \mapsto (D^\alpha f)_{|\alpha|\le m+1}$ and applying Hahn–Banach yields measurable $h_{j, \alpha} \in L^\infty(B)$ ($|\alpha| \le m+1$) with
   $$\max_{|\alpha| \le m+1} \|h_{j, \alpha}\|_{L^\infty(B)} = \varepsilon(z_j), \qquad \langle f, a \circ \varphi_{z_j} \rangle = \sum_{|\alpha|\le m+1} \int_B (D^\alpha f)(w)\, h_{j, \alpha}(w)\,dA(w) \quad (\forall f \in C_c^\infty(B)).$$

2. **Pullback to $D_{z_j} = \varphi_{z_j}(B)$:** Let $\psi \in C_c^\infty(D_{z_j})$ and set $f := U_{z_j} \psi \in C_c^\infty(B)$, so $U_{z_j} f = \psi$ (Lemma 2). Using $D^\alpha_w(U_{z_j}\psi)(w) = \sum_{|\beta|\le |\alpha|} (D^\beta \psi)(\varphi_{z_j}(w)) P_{z_j, \alpha, \beta}(w)$ and substituting $u = \varphi_{z_j}(w)$ ($w = \varphi_{z_j}(u)$, $dA(w) = |\varphi_{z_j}'(w)|^{-2} dA(u)$):
   $$\langle \psi, a \rangle = \langle U_{z_j} f, a \rangle = \langle f, a \circ \varphi_{z_j} \rangle = \sum_{|\beta| \le m+1} \int_{D_{z_j}} (D^\beta \psi)(u) \, g_{j, \beta}(u)\,dA(u),$$
   where, for $u \in D_{z_j}$ ($w = \varphi_{z_j}(u) \in B$, $\nu(w) \ge 7/16$),
   $$g_{j, \beta}(u) := \sum_{|\beta| \le |\alpha| \le m+1} h_{j, \alpha}(\varphi_{z_j}(u)) \, \frac{P_{z_j, \alpha, \beta}(\varphi_{z_j}(u))}{|\varphi_{z_j}'(\varphi_{z_j}(u))|^2}.$$
   By Lemma 2, $\frac{|P_{z_j, \alpha, \beta}(w)|}{|\varphi_{z_j}'(w)|^2} \le C_{\alpha, \beta}\,\nu(w)^{-|\alpha|}\nu(\varphi_{z_j}(w))^{|\beta|} \le C_{\alpha, \beta} (16/7)^{m+1} \nu(u)^{|\beta|}$, so $g_{j, \beta}$ is measurable on $D_{z_j}$ with
   $$\nu(u)^{-|\beta|} |g_{j, \beta}(u)| \le C_m' \, \varepsilon(z_j) \qquad \text{for a.e. } u \in D_{z_j}.$$

3. **Global gluing via $\{\chi_j\}$:** For any $\psi \in C_c^\infty(\mathbb{D})$, the sum $\psi = \sum_{j=1}^\infty \chi_j \psi$ is finite (Lemma 6(1)) and $\chi_j \psi \in C_c^\infty(D_{z_j})$. Expanding $D^\beta(\chi_j \psi) = \sum_{\gamma \le \beta} \binom{\beta}{\gamma} (D^{\beta - \gamma}\chi_j)(D^\gamma \psi)$ gives
   $$\langle \psi, a \rangle = \sum_{j=1}^\infty \langle \chi_j \psi, a \rangle = \sum_{|\gamma| \le m+1} \int_{\mathbb{D}} (D^\gamma \psi)(u)\, b_\gamma(u)\,dA(u),$$
   where for each $|\gamma| \le m+1$,
   $$b_\gamma(u) := \sum_{j : u \in D_{z_j}} \sum_{\substack{\beta \ge \gamma \\ |\beta| \le m+1}} \binom{\beta}{\gamma} (D^{\beta - \gamma} \chi_j)(u) \, g_{j, \beta}(u).$$
   By local finiteness (at most $112$ terms at any $u \in \mathbb{D}$), each $b_\gamma$ is Lebesgue measurable on $\mathbb{D}$. By Lemma 6(3) and the bound on $g_{j,\beta}$, for a.e. $u \in \mathbb{D}$:
   $$\nu(u)^{-|\gamma|} |b_\gamma(u)| \le \sum_{j : u \in D_{z_j}} \sum_{\substack{\beta \ge \gamma \\ |\beta| \le m+1}} \binom{\beta}{\gamma} \nu(u)^{-|\gamma|} \cdot \Big(K_{m, \beta-\gamma} \nu(u)^{-(|\beta|-|\gamma|)}\Big) \cdot \Big(C_m' \nu(u)^{|\beta|} \varepsilon(z_j)\Big) \le C_m'' \max_{j : u \in D_{z_j}} \varepsilon(z_j),$$
   because the exponents of $\nu(u)$ cancel identically: $-|\gamma| - (|\beta| - |\gamma|) + |\beta| = 0$.

4. **Global boundedness and boundary vanishing:** Combining the pointwise bound above with the uniform estimate $\varepsilon(z_j) \le M$ from Lemma 5 shows $b_\gamma \in L^\infty_{\nu^{-|\gamma|}}(\mathbb{D})$ with $\|\nu^{-|\gamma|} b_\gamma\|_{L^\infty(\mathbb{D})} \le C_m'' M$. Moreover, by Lemma 6(2), if $|u| > r$ and $u \in D_{z_j}$, then $\nu(z_j) < \frac{64}{7}\nu(u) < \frac{64}{7}(1 - r^2)$, so $\inf\{|z_j| : D_{z_j} \cap \{|u|>r\} \ne \emptyset\} \to 1^-$ as $r \to 1^-$. Since $\varepsilon(z) \to 0$ as $|z| \to 1^-$ (Lemma 5),
   $$\lim_{r \to 1^-} \mathrm{ess\,sup}_{r < |u| < 1} \nu(u)^{-|\gamma|} |b_\gamma(u)| \le C_m'' \lim_{r \to 1^-} \sup_{\nu(z_j) < \frac{64}{7}(1-r^2)} \varepsilon(z_j) = 0 \qquad (\forall |\gamma| \le m+1).$$
   The identity $a = \sum_{|\gamma|\le m+1} (-1)^{|\gamma|} D^\gamma b_\gamma$ holds in $\mathcal{D}'(\mathbb{D})$ and (by Lemma 1) on all of $W_\nu^{m+1,1}(\mathbb{D})$. This proves Part II. $\blacksquare$

---

### Proof of Part III (Direct PTV-Framework $A^p$ Compactness Criterion)

Fix $1 < p < \infty$ with conjugate exponent $p' = p/(p-1)$ and $a \in W_\nu^{-m,\infty}(\mathbb{D})$.

- **($\Leftarrow$) Sufficiency:** By Part II, $a = \sum_{|\alpha|\le m+1} (-1)^{|\alpha|} D^\alpha b_\alpha$ with $\delta(r) := \max_{|\alpha|\le m+1} \mathrm{ess\,sup}_{|z|>r} \nu(z)^{-|\alpha|}|b_\alpha(z)| \to 0$ as $r \to 1^-$. Compactness of $T_a$ on $A^p(\mathbb{D})$ follows immediately from Theorem 4.2 of Perälä–Taskinen–Virtanen `[25]` applied at order $m+1$. Directly, decomposing $a = a_r^{\mathrm{in}} + a_r^{\mathrm{out}}$ with $a_r^{\mathrm{in}} = \sum_{|\alpha|\le m+1} (-1)^{|\alpha|} D^\alpha(b_\alpha \mathbf{1}_{|z|\le r})$ and $a_r^{\mathrm{out}} = \sum_{|\alpha|\le m+1} (-1)^{|\alpha|} D^\alpha(b_\alpha \mathbf{1}_{|z|>r})$:
  - $A^p(\mathbb{D})$ is reflexive ($1 < p < \infty$), so sequential weak-to-norm continuity certifies compactness. If $f_n \rightharpoonup 0$ weakly in $A^p(\mathbb{D})$, then by Montel's theorem $D^\alpha f_n \to 0$ uniformly on $\overline{B(0, r)}$ for every $|\alpha| \le m+1$. Since $\sup_{|w|\le r,\, z\in\mathbb{D}} |D^\beta_w (1 - z\bar w)^{-2}| \le C_{r, \beta} (1-r)^{-2-|\beta|} < \infty$, the common duality definition (2.11) (which is independent of the choice of Sobolev order $m$ or $m+1$ and exponent $p$ on $H^\infty(\mathbb{D})$) gives $\sup_{z\in\mathbb{D}} |(T_{a_r^{\mathrm{in}}} f_n)(z)| \to 0$, hence $\|T_{a_r^{\mathrm{in}}} f_n\|_{A^p} \to 0$. Thus $T_{a_r^{\mathrm{in}}}$ is compact on $A^p(\mathbb{D})$.
  - By Theorem 3.1 of `[25]` (proved via the weighted derivative estimate $\|\nu^j f^{(j)}\|_p \lesssim \|f\|_{A^p}$ and boundedness of the positive-kernel Bergman projection on $L^p(\mathbb{D})$),
    $$\|T_a - T_{a_r^{\mathrm{in}}}\|_{A^p \to A^p} = \|T_{a_r^{\mathrm{out}}}\|_{A^p \to A^p} \le C_{m+1, p} \|a_r^{\mathrm{out}}; W_\nu^{-(m+1),\infty}\| \le C_{m+1, p}\,\delta(r) \longrightarrow 0 \quad (r \to 1^-).$$
  - Being the operator-norm limit of compact operators $T_{a_r^{\mathrm{in}}}$, $T_a$ is compact on $A^p(\mathbb{D})$.

- **($\Rightarrow$) Necessity:** Assume $T_a : A^p(\mathbb{D}) \to A^p(\mathbb{D})$ is compact. For $z \in \mathbb{D}$, define
  $$k_{z,p}(w) := \frac{(1-|z|^2)^{2/p'}}{(1 - \bar z w)^2}, \qquad k_{z,p'}(w) := \frac{(1-|z|^2)^{2/p}}{(1 - \bar z w)^2}.$$
  Both lie in $H^\infty(\mathbb{D}) \subset A^p(\mathbb{D}) \cap A^{p'}(\mathbb{D}) \cap A^2(\mathbb{D})$. Substituting $w = \varphi_z(\zeta)$ ($dA(w) = \frac{(1-|z|^2)^2}{|1-\bar z \zeta|^4} dA(\zeta)$, $1 - \bar z \varphi_z(\zeta) = \frac{1-|z|^2}{1-\bar z\zeta}$) gives
  $$\|k_{z,p}\|_{A^p}^p = \int_{\mathbb{D}} |1 - \bar z \zeta|^{2p - 4}\,dA(\zeta) \le C_p < \infty \qquad (\forall z \in \mathbb{D}).$$
  Indeed: if $p \ge 2$, the integrand is $\le 2^{2p-4}$; if $1 < p < 2$ and $|z| < 1/2$, $|1 - \bar z \zeta| \ge 1/2$ so the integrand is $\le 2^{4-2p}$; if $1 < p < 2$ and $|z| \ge 1/2$, substituting $\xi = 1 - \bar z \zeta$ ($dA(\zeta) = |z|^{-2}\,dA(\xi) \le 4\,dA(\xi)$ with $|\xi| < 2$) yields
  $$\int_{\mathbb{D}} |1 - \bar z \zeta|^{2p-4}\,dA(\zeta) \le 4 \int_{B(0, 2)} |\xi|^{2p-4}\,dA(\xi) = 4 \int_0^2 2 r^{2p-3}\,dr = \frac{4 \cdot 2^{2p-2}}{p-1} < \infty.$$
  Symmetrically $\|k_{z,p'}\|_{A^{p'}} \le C_{p'}$ uniformly in $z \in \mathbb{D}$. For every monomial $w^n$ ($n \ge 0$), $\langle k_{z,p}, w^n \rangle_{A^2} = (1-|z|^2)^{2/p'} \bar z^n \to 0$ as $|z| \to 1^-$ (since $2/p' > 0$). Because polynomials are dense in $A^{p'}(\mathbb{D}) \cong (A^p(\mathbb{D}))^*$, $k_{z,p} \rightharpoonup 0$ weakly in $A^p(\mathbb{D})$ as $|z| \to 1^-$.

  By compactness of $T_a$ on $A^p(\mathbb{D})$, $\|T_a k_{z,p}\|_{A^p} \to 0$ as $|z| \to 1^-$. Since $k_{z,p} \in H^\infty(\mathbb{D}) \subset A^2(\mathbb{D}) \cap A^p(\mathbb{D})$ and $T_a k_{z,p} \in A^2(\mathbb{D})$ is given by the common formula (2.11), the reproducing property of $K_z$ on $A^2(\mathbb{D})$ yields
  $$\langle T_a k_{z,p}, k_{z,p'} \rangle_{A^2} = (1-|z|^2)^{2/p} (T_a k_{z,p})(z) = \sum_{|\alpha|\le m} \int_{\mathbb{D}} D^\alpha_\zeta\!\left(\frac{(1-|z|^2)^{2/p + 2/p'}}{(1-\bar z\zeta)^2(1-z\bar\zeta)^2}\right) b_\alpha(\zeta)\,dA(\zeta) = \langle |k_z|^2, a \rangle = \tilde a(z).$$
  By Hölder's inequality,
  $$|\tilde a(z)| = |\langle T_a k_{z,p}, k_{z,p'} \rangle_{A^2}| \le \|T_a k_{z,p}\|_{A^p} \|k_{z,p'}\|_{A^{p'}} \le C_{p'} \|T_a k_{z,p}\|_{A^p} \longrightarrow 0 \qquad \text{as } |z| \to 1^-.$$
  This proves Part III. $\blacksquare$

---

## 4. Computational Sanity Checks

The companion stdlib-only script `verify.py` passes `python -O -W error verify.py` and prints `ALL CHECKS PASSED`. It performs exact `Fraction` and finite-sample numerical sanity checks (not a replacement for the analytic proofs above) on:
1. Algebraic Möbius automorphism identities ($\varphi_z \circ \varphi_z = \mathrm{id}$, $\nu(\varphi_z(w)) = \nu(w)|\varphi_z'(w)|$, $|k_w(\varphi_z(\zeta))|^2|\varphi_z'(\zeta)|^2 = |k_{\varphi_z(w)}(\zeta)|^2$, higher derivative formula $\varphi_z^{(r)}(w)$).
2. Exact combinatorial Berezin derivative identity $\sum_{j=0}^m \binom{m}{j}(j+1)!(m-j+1)! = \frac{(m+3)!}{6}$ ($m = 0, \dots, 12$) and finite-grid derivative bound samples.
3. Part I disk geometry (disjointness of $\widetilde B_k$, weight comparability $\frac{4}{5}\nu_k \le \nu(z) \le \frac{6}{5}\nu_k$, Harnack ratio $5/3$), polynomial-bump scaling identities, truncated partial-sum samples of $\tilde a(z)$ at selected points, hyperbolic overlap bound $N_0 \le 112$, and transformed $A^p$ kernel norm quadrature samples.


## Method, Formal Verification, Limitations, and Reproduction

- **Method and formal proof (`Solution.lean`):** Machine-checked Lean 4 / Mathlib formalization (`artifacts/s66lem-ptv-problem-8-distributional-toeplitz/Solution.lean`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).
- **Scope and limitations:** Every formalized theorem in `Solution.lean` is checked without `sorry`, `admit`, or custom axioms; any surrounding context or numerical checks are documented above and in `verify.py`.
- **Reproduction:** Run `python tools/lean_check.py submissions/solutions/FORM-20299/artifacts/s66lem-ptv-problem-8-distributional-toeplitz/Solution.lean` (and `python -O -W error submissions/solutions/FORM-20299/artifacts/s66lem-ptv-problem-8-distributional-toeplitz/verify.py`).

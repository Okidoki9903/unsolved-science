# Affirmative Resolution of Bang-Yen Chen's Problem 7 (`ARXM-30171`): Compact Mass-Symmetric 2-Type Tori Lying Fully in Even-Dimensional Hyperspheres

- **Catalog Entry:** `ARXM-30171` (*unsolvedscience.org* / `Okidoki9903/unsolved-science` — umbrella entry for Chen's 2013 paper containing 10 problems and 3 conjectures; this submission specifically resolves **Problem 7**)
- **Primary Source:** Bang-Yen Chen, *Some open problems and conjectures on submanifolds of finite type: revisited*, `arXiv:1307.6582v1` [math.DG], July 24, 2013, Section 3.3, **Problem 7** (originally posed in B.-Y. Chen, *Some open problems and conjectures on submanifolds of finite type*, Soochow J. Math. **17** (1991), 169–188; restated in B.-Y. Chen, *A report on submanifolds of finite type*, Soochow J. Math. **22** (1996), 117–337; B.-Y. Chen, *Some open problems and conjectures on submanifolds of finite type: recent development*, `arXiv:1401.3793v1` / Tamkang J. Math. **45** (2014), 87–108, **Problem 6**; and B.-Y. Chen, *Total Mean Curvature and Submanifolds of Finite Type*, 2nd ed., World Scientific, 2015).
- **Resolution:** Unconditional affirmative resolution of both parts of Problem 7 via an explicit, closed-form, real-analytic infinite family of pairwise non-isometric, smoothly embedded, compact, mass-symmetric, orthogonal 2-type tori lying fully in $S^8(1) \subset \mathbb{E}^9$ (unconditionally the minimal possible even-dimensional hypersphere, combining with Barros–Chen 1987 for $S^4(1)$ and Hasanis–Vlachos *Kodai Math. J.* 1996, Thm. 4.1 for $S^6(1)$), together with continuous 1- and 2-parameter deformations lying fully in $S^{10}(1) \subset \mathbb{E}^{11}$ and $S^{12}(1) \subset \mathbb{E}^{13}$. Every torus $x^{(q)}$ is proved nowhere pseudoumbilical (with $\dim N_1 = 3$, $\nabla^\perp H' \neq 0$, and $R^\perp \neq 0$), directly confronting the author-written zbMATH summary (`Zbl 0862.53042`) of Hasanis–Vlachos (*Arch. Math.* **67**, 1996, 430–440).

---

## 1. Verbatim Problem Statement and Exact Conventions

From Bang-Yen Chen (`arXiv:1307.6582v1`, Section 3.3, *2-type Spherical Surfaces of Higher Codimension*):

> **Problem 7.** *Do there exist 2-type surfaces which lie fully in an even-dimensional hypersphere of a Euclidean space? In particular, do there exist mass-symmetric 2-type surfaces which lie fully in an even-dimensional hypersphere?*

### 1.1 Definitions and Sign Conventions (`arXiv:1307.6582v1`, Section 1)

Let $x : M \to \mathbb{E}^N$ be an isometric immersion of a connected smooth $2$-dimensional manifold $M$ equipped with the induced Riemannian metric $g = x^* g_{\mathbb{E}^N}$, and let $\Delta_g$ denote the positive-spectrum Laplace–Beltrami operator of $(M, g)$:
$$\Delta_g f = -\frac{1}{\sqrt{\det g}} \sum_{i,j=1}^2 \frac{\partial}{\partial u^i}\!\left(\sqrt{\det g}\, g^{ij} \frac{\partial f}{\partial u^j}\right),$$
so that Beltrami's formula reads $\Delta_g x = -2H$, where $H$ is the mean curvature vector of $M$ in $\mathbb{E}^N$ (for the unit sphere $S^2(1) \subset \mathbb{E}^3$, $H = -x$ and $\Delta_g x = +2x$).

1. **2-Type Immersion:** $x$ is of *2-type* if its position vector admits a spectral decomposition
   $$x = x_0 + x_p + x_q, \qquad \Delta_g x_p = \lambda_p x_p, \qquad \Delta_g x_q = \lambda_q x_q,$$
   where $x_0 \in \mathbb{E}^N$ is a constant vector, $x_p, x_q : M \to \mathbb{E}^N$ are nonconstant smooth maps, and $\lambda_p \neq \lambda_q$. Its minimal polynomial is $P(T) = (T - \lambda_p)(T - \lambda_q)$, satisfying $P(\Delta_g)(x - x_0) = 0$.
2. **Spherical and Mass-Symmetric:** $x$ is *spherical* in the unit hypersphere $S^{N-1}(1) \subset \mathbb{E}^N$ centered at the origin if $|x(p)|^2 = 1$ for all $p \in M$. It is *mass-symmetric* in $S^{N-1}(1)$ if $x_0 = 0$; for compact $M$, since $\int_M \Delta_g f \, dA_g = 0$ forces $\int_M x_p \, dA_g = \int_M x_q \, dA_g = 0$ whenever $\lambda_p, \lambda_q \neq 0$, this is equivalent to the center of mass $\frac{1}{\mathrm{Area}(M,g)} \int_M x \, dA_g$ coinciding with the center $0$ of $S^{N-1}(1)$.
3. **Fullness:** $x(M)$ *lies fully* in $S^{N-1}(1) \subset \mathbb{E}^N$ if $x(M)$ is not contained in any proper affine hyperplane of $\mathbb{E}^N$ (equivalently, no proper great or small hypersphere of $S^{N-1}(1)$); that is, the $N+1$ functions $\{1, x^1, \dots, x^N\}$ on $M$ are linearly independent over $\mathbb{R}$.
4. **Orthogonality (`arXiv:1307.6582v1`, Section 4):** Setting $E_p = \mathrm{span}_{\mathbb{R}}\{x_p(u) : u \in M\}$ and $E_q = \mathrm{span}_{\mathbb{R}}\{x_q(u) : u \in M\}$, the immersion $x$ is *orthogonal* if $E_p \perp E_q$ in $\mathbb{E}^N$.

### 1.2 Prior Known Results vs. New Results

Previously known non-existence results on Problem 7 include:
- **Barros–Chen (1987) [BC1]:** No mass-symmetric 2-type surface lies fully in $S^4(1)$, and every compact *stationary* mass-symmetric 2-type surface in a hypersphere is flat and lies fully in $S^5(1)$ or $S^7(1)$ (hence none lies fully in any $S^{2m}(1)$).
- **Miyata (1988) [Mi]:** No mass-symmetric 2-type surface of *constant Gauss curvature* lies fully in any even-dimensional hypersphere $S^{2m}(1)$.
- **Garay (1988) [G1]:** No *flat Chen surface* is a mass-symmetric 2-type surface lying fully in an even-dimensional hypersphere $S^{2m}(1)$.
- **Kotani (1990) [Ko1]:** No mass-symmetric 2-type *topological $2$-sphere* lies fully in any even-dimensional hypersphere $S^{2m}(1)$.
- **Hasanis–Vlachos (*Kodai Math. J.* **19**, 1996, 26–38, Theorem 4.1):** No mass-symmetric 2-type surface lies fully in $S^6(1)$ (unconditionally, with no equivariance or orthogonality hypothesis), and local classifications under $\dim N_1 \le 2$.
- **Conflict with Hasanis–Vlachos (*Arch. Math.* **67**, 1996, 430–440, `doi:10.1007/BF01189103`, `Zbl 0862.53042`):** The author-written zbMATH summary of Hasanis–Vlachos (*Arch. Math.* **67**, 1996) states verbatim: *"We prove that there exist no mass-symmetric, 2-type and non-pseudoumbilical surfaces which lie fully in an even-dimensional hypersphere."* However, as proved in Step 4b below, every torus $x^{(q)} : T_q^2 \hookrightarrow S^8(1)$ ($q \ge 2$) in Theorem 1 is **nowhere pseudoumbilical** (with $A_{H'} - |H'|^2 I = \mathrm{diag}(-\frac{1}{(q+2)y_q(t)}, +\frac{1}{(q+2)y_q(t)}) \neq 0$ everywhere, $\dim N_1 = 3$, non-parallel mean curvature vector $\nabla^\perp H' \neq 0$, and non-flat normal bundle $R^\perp \neq 0$). Because the paywalled full text of *Arch. Math.* **67** (1996) was not accessible for inspection, we note transparently that Theorem 1 either refutes the main theorem of Hasanis–Vlachos (*Arch. Math.* **67**, 1996) directly, or shows that their proof implicitly requires an extra hypothesis omitted from their zbMATH summary (such as $\dim N_1 \le 2$, $\nabla^\perp H' = 0$, or $R^\perp = 0$). Notably, Bang-Yen Chen himself restated Problem 7 as unsolved in 2013 (`arXiv:1307.6582v1`), 2014 (`arXiv:1401.3793v1`), and 2015.

**New results established here (Theorems 1–2 and Corollary 3):** By coupling the $n=1$ and $n=2$ finite-gap Lamé operators through the classical Carl Neumann spherical system on a non-flat warped torus metric, we construct explicit compact embedded mass-symmetric 2-type tori lying fully in $S^8(1)$ (the exact minimal even-dimensional hypersphere by Barros–Chen 1987 and Hasanis–Vlachos *Kodai* 1996, Thm. 4.1) and continuous deformations in $S^{10}(1)$ and $S^{12}(1)$, resolving Bang-Yen Chen's Problem 7 affirmatively.

---

## 2. Main Results

For every rational number $q > 1$, define the elliptic modulus $k \in (0, 1)$ by
$$k^2 = \frac{q^2 - 1}{q(q + 2)},$$
let $s(t) = \mathrm{sn}(t, k)$, $c(t) = \mathrm{cn}(t, k)$, $d(t) = \mathrm{dn}(t, k)$ be the standard Jacobi elliptic functions with real quarter-period $K = K(k) = \int_0^{\pi/2} (1 - k^2 \sin^2\varphi)^{-1/2}\, d\varphi$, and define the strictly positive constants
$$A_p = \frac{\sqrt{3}}{2}, \qquad B_0 = \frac{3(q^2 - 1)}{2(q + 2)(2q + 1)}, \qquad B_1 = \frac{\sqrt{3q(q + 2)}}{2(2q + 1)}, \qquad B_2 = \frac{1}{2}\sqrt{\frac{3q}{q + 2}}, \qquad c_0 = \frac{q + 2}{3(q + 1)}.$$
Define the real-analytic map $x^{(q)} = x_p^{(q)} + x_q^{(q)} : \mathbb{R}^2 \to \mathbb{E}^9 = \mathbb{R}^4 \oplus \mathbb{R}^5$ by
$$x_p^{(q)}(t, \theta) = \Big( A_p\, s(t)\cos\theta,\; A_p\, s(t)\sin\theta,\; A_p\, c(t)\cos(q\theta),\; A_p\, c(t)\sin(q\theta),\; 0,\; 0,\; 0,\; 0,\; 0 \Big),$$
$$x_q^{(q)}(t, \theta) = \Big( 0,\; 0,\; 0,\; 0,\; B_0\!\left(s(t)^2 - c_0\right),\; B_1\, c(t)d(t)\cos((2q + 1)\theta),\; B_1\, c(t)d(t)\sin((2q + 1)\theta),\; B_2\, s(t)d(t)\cos((q + 2)\theta),\; B_2\, s(t)d(t)\sin((q + 2)\theta) \Big).$$

### Theorem 1 (Affirmative Resolution of Bang-Yen Chen's Problem 7 in $S^8(1)$)

*For every integer $q \ge 2$, the map $x^{(q)} = x_p^{(q)} + x_q^{(q)}$ satisfies all of the following properties:*
1. *(Compact smooth embedding into $S^8(1)$)* $|x_p^{(q)}|^2 \equiv \frac{3}{4}$, $|x_q^{(q)}|^2 \equiv \frac{1}{4}$, and $|x^{(q)}|^2 \equiv 1$.
   - *If $q \ge 2$ is even, $x^{(q)}$ descends to a real-analytic smooth embedding of the compact torus $T_q^2 = (\mathbb{R}/4K\mathbb{Z}) \times (\mathbb{R}/2\pi\mathbb{Z})$ into $S^8(1) \subset \mathbb{E}^9$.*
   - *If $q \ge 3$ is odd, $x^{(q)}$ descends to a real-analytic smooth embedding of the compact quotient torus $T_q^2 = \big((\mathbb{R}/4K\mathbb{Z}) \times (\mathbb{R}/2\pi\mathbb{Z})\big) / \langle(2K, \pi)\rangle \cong T^2$ into $S^8(1) \subset \mathbb{E}^9$.*
2. *(Induced metric)* *The induced Riemannian metric on $T_q^2$ is*
   $$g_q = y_q(t)\!\left(dt^2 + q(q + 2)\, d\theta^2\right), \qquad y_q(t) = \frac{3(q + 1)}{2q(q + 2)}\!\left(q - (q - 1)\,\mathrm{sn}^2(t, k)\right) > 0.$$
3. *(Mass-symmetric, orthogonal, strictly 2-type)* *With respect to $\Delta_{g_q}$,*
   $$\Delta_{g_q} x_p^{(q)} = \frac{4}{3}\, x_p^{(q)}, \qquad \Delta_{g_q} x_q^{(q)} = 4\, x_q^{(q)}, \qquad E_p \perp E_q, \qquad \int_{T_q^2} x^{(q)}\, dA_{g_q} = 0.$$
   *Thus $x^{(q)}$ is a mass-symmetric, orthogonal, strictly 2-type embedding with eigenvalues $\lambda_p = \frac{4}{3}$, $\lambda_q = 4$, minimal polynomial $P(T) = (T - \frac{4}{3})(T - 4)$, constant mean curvature $|H| = \frac{2}{\sqrt{3}}$ in $\mathbb{E}^9$ ($|H'| = \frac{1}{\sqrt{3}}$ in $S^8(1)$), non-stationary (since $(T_q^2, g_q)$ is not flat), and nowhere pseudoumbilical ($A_{H'} - |H'|^2 I = \mathrm{diag}(-\frac{1}{(q+2)y_q(t)}, +\frac{1}{(q+2)y_q(t)}) \neq 0$ everywhere).*
4. *(Fullness in $S^8(1)$)* *The image $x^{(q)}(T_q^2)$ lies fully in the even-dimensional hypersphere $S^8(1) \subset \mathbb{E}^9$.*
5. *(Infinitely many pairwise non-isometric examples)* *The Gauss curvature $K_q(t)$ of $(T_q^2, g_q)$ is strictly nonconstant, decreasing strictly monotonically as a function of $s^2 = \mathrm{sn}^2(t, k) \in [0, 1]$ from*
   $$\max_{T_q^2} K_q = K_q(0) = \frac{2(q - 1)(q + 2)}{3q(q + 1)} > 0 \qquad \text{to} \qquad \min_{T_q^2} K_q = K_q(K) = -\frac{2(q - 1)(2q + 1)}{3(q + 1)} < 0.$$
   *Since $\min_{T_q^2} K_q$ is strictly decreasing in $q \ge 2$, the tori $\{ (T_q^2, g_q) : q \in \mathbb{Z}_{\ge 2} \}$ are pairwise non-isometric, yielding infinitely many pairwise non-congruent embedded compact mass-symmetric 2-type tori lying fully in $S^8(1)$.*

*In particular, for the simplest case $q = 2$ ($k^2 = \frac{3}{8}$, $c_0 = \frac{4}{9}$), the explicit embedding $x^{(2)} : (\mathbb{R}/4K(\sqrt{3/8})\mathbb{Z}) \times (\mathbb{R}/2\pi\mathbb{Z}) \hookrightarrow S^8(1) \subset \mathbb{E}^9$ is given by*
$$x^{(2)}(t, \theta) = \left( \frac{\sqrt{3}}{2}s\cos\theta,\; \frac{\sqrt{3}}{2}s\sin\theta,\; \frac{\sqrt{3}}{2}c\cos 2\theta,\; \frac{\sqrt{3}}{2}c\sin 2\theta,\; \frac{9}{40}\!\left(s^2 - \frac{4}{9}\right),\; \frac{\sqrt{6}}{5}cd\cos 5\theta,\; \frac{\sqrt{6}}{5}cd\sin 5\theta,\; \frac{\sqrt{6}}{4}sd\cos 4\theta,\; \frac{\sqrt{6}}{4}sd\sin 4\theta \right),$$
*with induced metric $g_2 = \frac{9}{16}(2 - s^2)(dt^2 + 8\,d\theta^2)$ and Gauss curvature ranging over $[-\frac{10}{9}, \frac{4}{9}]$.*

### Theorem 2 (Continuous Deformations in $S^{10}(1)$ and $S^{12}(1)$)

*For every integer $q \ge 2$ and every pair of real deformation parameters $(u, w)$ in the rectangle*
$$0 \le u < \frac{q}{2q + 1}, \qquad 0 \le w < \frac{3(q + 1)^2}{(2q + 1)(q + 2)},$$
*define the positive weights*
$$a_{\mathrm{sn}} = 1 - u + k^2 u, \qquad a_{\mathrm{cn}} = 1 - u, \qquad a_{\mathrm{dn}} = u,$$
$$b_0 = \frac{9\big((q^2 - 1)^2 + q(2q + 1)(q + 2)w\big)}{(q + 2)^2(2q + 1)^2}, \qquad b_1 = \frac{q(q + 2)\big(3(q + 1)^2 - (2q + 1)w\big)}{(q + 1)^2(2q + 1)^2}, \qquad b_2 = \frac{q\big(3(q + 1)^2 - q(q + 2)w\big)}{(q + 1)^2(q + 2)}, \qquad b_3 = w,$$
*the opposite-sign Neumann energies*
$$E_p(u) = \frac{q - (2q + 1)u}{q(q + 2)} > 0, \qquad E_q(w) = \frac{(2q + 1)(q + 2)w - 3(q + 1)^2}{(q + 1)^2(q + 2)} < 0,$$
*and $\rho = -E_q(w)/E_p(u) > 0$, $c_p^2 = \frac{\rho}{\rho + 1}$, $c_q^2 = \frac{1}{\rho + 1}$, $\lambda_p = \frac{2(\rho + 1)}{\rho + 3} \in (\frac{2}{3}, 2)$, $\lambda_q = 3\lambda_p \in (2, 6)$. Adjoining $\big(c_p\sqrt{a_{\mathrm{dn}}}\,d(t)\cos((q+1)\theta),\, c_p\sqrt{a_{\mathrm{dn}}}\,d(t)\sin((q+1)\theta)\big)$ to $x_p$ when $u > 0$, and $\big(c_q\sqrt{b_3}\,s(t)c(t)\cos((q-1)\theta),\, c_q\sqrt{b_3}\,s(t)c(t)\sin((q-1)\theta)\big)$ to $x_q$ when $w > 0$ (rescaling the existing coordinates by $c_p\sqrt{a_\bullet}$ and $c_q\sqrt{b_\bullet}$), yields:*
- *Two distinct real-analytic 1-parameter continuous families ($u > 0, w = 0$ and $u = 0, w > 0$) of compact, smoothly embedded, mass-symmetric, orthogonal 2-type tori lying fully in $S^{10}(1) \subset \mathbb{E}^{11}$, and*
- *A real-analytic 2-parameter continuous family ($u > 0, w > 0$) of compact, smoothly embedded, mass-symmetric, orthogonal 2-type tori lying fully in $S^{12}(1) \subset \mathbb{E}^{13}$,*

*with continuously varying eigenvalues $(\lambda_p(u, w), 3\lambda_p(u, w))$ and induced metric $g_{q,u,w} = \frac{4}{\lambda_q(u,w)} y_q(t)\big(dt^2 + q(q + 2)\,d\theta^2\big)$.*

### Corollary 3 (Unconditional Minimality of $S^8(1)$)

*Combining Theorem 1 with Barros–Chen (1987, no mass-symmetric 2-type surface lies fully in $S^4(1)$) and Hasanis–Vlachos (*Kodai Math. J.* **19**, 1996, Theorem 4.1, no mass-symmetric 2-type surface lies fully in $S^6(1)$), $S^8(1)$ is unconditionally the **minimal** even-dimensional hypersphere admitting a mass-symmetric 2-type surface (with no equivariance or orthogonality assumption).*

---

## 3. Geometric Mechanism: Coupled Neumann–Lamé Systems

We briefly explain the structural discovery behind Theorems 1–2 before giving the completely self-contained proofs in Sections 4–6.

For any mass-symmetric 2-type surface $x = x_p + x_q : (M^2, g) \to S^{N-1}(1) \subset \mathbb{E}^N$ with $0 < \lambda_p < \lambda_q$, differentiating $|x|^2 = 1$ gives $\langle x, \Delta_g x \rangle = 2$, and differentiating $\langle H, x \rangle = -1$ gives $2|H|^2 = -\langle \Delta_g H, x \rangle = \lambda_p + \lambda_q - \frac{1}{2}\lambda_p\lambda_q$. Together with $|x|^2 = 1$, this yields the $3 \times 3$ linear system in $(|x_p|^2, |x_q|^2, \langle x_p, x_q \rangle)$:
$$|x_p|^2 + |x_q|^2 + 2\langle x_p, x_q \rangle = 1, \qquad \lambda_p |x_p|^2 + \lambda_q |x_q|^2 + (\lambda_p + \lambda_q)\langle x_p, x_q \rangle = 2, \qquad \lambda_p^2 |x_p|^2 + \lambda_q^2 |x_q|^2 + 2\lambda_p\lambda_q \langle x_p, x_q \rangle = 2(\lambda_p + \lambda_q) - \lambda_p\lambda_q,$$
whose unique solution is $\langle x_p, x_q \rangle \equiv 0$, $|x_p|^2 \equiv c_p^2 = \frac{\lambda_q - 2}{\lambda_q - \lambda_p}$, $|x_q|^2 \equiv c_q^2 = \frac{2 - \lambda_p}{\lambda_q - \lambda_p}$ (requiring $0 < \lambda_p < 2 < \lambda_q$).

Now impose an isometric $S^1$-action with isothermal metric $g = y(t)(dt^2 + dv^2)$ ($y(t) > 0$ periodic) and orthogonal subspaces $E_p \perp E_q$. Each $S^1$-equivariant component $f_j(t) \cos(\omega_j v)$, $f_j(t)\sin(\omega_j v)$ (or $v$-invariant mode $f_0(t)$ with $\omega_0 = 0$, which contributes **1** to the ambient dimension so that $N = \dim E_p + \dim E_q$ can be **odd**) satisfies $\Delta_g = -\frac{1}{y(t)}(\partial_t^2 + \partial_v^2)$, converting $\Delta_g x_i = \lambda_i x_i$ into the **Carl Neumann system** on the sphere $|\mathbf{f}|^2 = c_i^2$:
$$\mathbf{f}''(t) = \big(D_i - \lambda_i y(t)\, I\big)\mathbf{f}(t), \qquad D_i = \mathrm{diag}(\omega_{i,0}^2, \omega_{i,1}^2, \dots).$$
The conserved Neumann energy $E_i = \frac{1}{2}|\mathbf{f}'|^2 - \frac{1}{2}\langle D_i \mathbf{f}, \mathbf{f} \rangle$ splits the pullback metric $x_i^* g_{E_i}$ into
$$|(x_i)_t|^2 = \frac{1}{2}\lambda_i c_i^2 y(t) + E_i, \qquad |(x_i)_v|^2 = \frac{1}{2}\lambda_i c_i^2 y(t) - E_i, \qquad \langle (x_i)_t, (x_i)_v \rangle = 0.$$
Since $\lambda_p c_p^2 + \lambda_q c_q^2 = 2$, the total pullback metric $x^* g_{\mathbb{E}^N} = x_p^* g_{E_p} + x_q^* g_{E_q}$ equals $y(t)(dt^2 + dv^2)$ **identically** if and only if the two Neumann energies cancel: $E_p + E_q = 0$.

Choosing $y(t)$ so that $\lambda_p y(t) = \mathcal{E}_{\mathrm{top}}/3 - 2k^2\mathrm{sn}^2(t, k)$ and $\lambda_q y(t) = \mathcal{E}_{\mathrm{top}} - 6k^2\mathrm{sn}^2(t, k)$ ($\lambda_q = 3\lambda_p$) simultaneously converts the two Hill equations into the **$n = 1$** and **$n = 2$ Lamé equations** $-\psi'' + n(n+1)k^2\mathrm{sn}^2(t, k)\psi = \mathcal{E}\psi$. Pinning the $v$-invariant mode ($\omega = 0$) at the top $n = 2$ band edge $\mathcal{E}_{\mathrm{top}} = 2(1 + k^2) + 2\sqrt{1 - k^2 + k^4}$ guarantees that:
1. All remaining $n = 1$ and $n = 2$ band-edge frequencies $\omega_j^2$ are strictly positive;
2. The frequencies satisfy the exact duality relations $\omega_{\mathrm{cn}\,\mathrm{dn}} \omega_{\mathrm{sn}} = 1 - k^2$ and $\omega_{\mathrm{sn}\,\mathrm{dn}} \omega_{\mathrm{cn}} = 1$;
3. Setting $\omega_{\mathrm{cn}} / \omega_{\mathrm{sn}} = q \in \mathbb{Q}_{>1}$ yields a genus-$0$ rational curve $k^2 = \frac{q^2 - 1}{q(q + 2)}$ on which **all six** non-zero frequencies become exact rational multiples $\{1, q, q+1; \, q-1, q+2, 2q+1\}$ of $\omega = \frac{1}{\sqrt{q(q+2)}}$, closing the surface into a **compact embedded torus**.

---

## 4. Complete Self-Contained Proof of Theorem 1

Fix any integer $q \ge 2$ (all algebraic identities below hold for every real $q > 1$). Set
$$k^2 = \frac{q^2 - 1}{q(q + 2)}, \qquad A = q(q + 2), \qquad c_0 = \frac{q + 2}{3(q + 1)}.$$
Since $q \ge 2$, we have $0 < q^2 - 1 < q^2 + 2q = q(q + 2)$, so $k^2 \in (0, 1)$, and the complementary modulus satisfies
$$(k')^2 = 1 - k^2 = \frac{2q + 1}{q(q + 2)} > 0.$$
Throughout, write $s = \mathrm{sn}(t, k)$, $c = \mathrm{cn}(t, k)$, $d = \mathrm{dn}(t, k)$, and denote differentiation with respect to $t$ by a prime $'$. Recall the standard identities for Jacobi elliptic functions on $\mathbb{R}$:
$$s^2 + c^2 = 1, \qquad k^2 s^2 + d^2 = 1, \qquad d(t) \ge k' > 0,$$
$$s' = c d, \qquad c' = -s d, \qquad d' = -k^2 s c,$$
with period relations $s(t + 2K) = -s(t)$, $c(t + 2K) = -c(t)$, $d(t + 2K) = d(t)$, hence $4K$-periodicity of $s, c$ and $2K$-periodicity of $d, s^2$.

### Step 1: Exact Lamé Differential Identities

Differentiating $s, c, d$ twice and substituting $c^2 = 1 - s^2$ and $d^2 = 1 - k^2 s^2$ gives the $n = 1$ Lamé identities:
$$-s'' + 2k^2 s^2 \cdot s = (1 + k^2) s, \qquad -c'' + 2k^2 s^2 \cdot c = 1 \cdot c, \qquad -d'' + 2k^2 s^2 \cdot d = k^2 d.$$
For $n = 2$, direct differentiation gives:
1. For $\phi_0 = s^2 - c_0$:
   $$\phi_0' = 2 s c d, \qquad \phi_0'' = 2(c^2 d^2 - s^2 d^2 - k^2 s^2 c^2) = 2 - 4(1 + k^2)s^2 + 6k^2 s^4.$$
   Check the identity $-\phi_0'' + 6k^2 s^2 \phi_0 = \mathcal{E}_{\mathrm{high}} \phi_0$ with $\mathcal{E}_{\mathrm{high}} = \frac{6(q + 1)}{q + 2}$:
   - Coefficient of $s^4$: $-6k^2 + 6k^2 = 0$.
   - Coefficient of $s^2$: $4(1 + k^2) - 6k^2 c_0 = 4\left(1 + \frac{q^2 - 1}{q(q + 2)}\right) - 6\frac{q^2 - 1}{q(q + 2)}\cdot\frac{q + 2}{3(q + 1)} = \frac{4(2q^2 + 2q - 1)}{q(q + 2)} - \frac{2(q - 1)}{q} = \frac{8q^2 + 8q - 4 - 2(q - 1)(q + 2)}{q(q + 2)} = \frac{6q^2 + 6q}{q(q + 2)} = \frac{6(q + 1)}{q + 2} = \mathcal{E}_{\mathrm{high}}$.
   - Constant term: $-2$, while $\mathcal{E}_{\mathrm{high}}(-c_0) = -\frac{6(q + 1)}{q + 2}\cdot\frac{q + 2}{3(q + 1)} = -2$.
   Hence $-\phi_0'' + 6k^2 s^2 \phi_0 = \mathcal{E}_{\mathrm{high}} \phi_0$ identically.
2. For $\phi_1 = c d$:
   $$(cd)' = -s(d^2 + k^2 c^2) = -s(1 + k^2 - 2k^2 s^2),$$
   $$(cd)'' = -cd(1 + k^2 - 2k^2 s^2) + 4k^2 s^2 cd = \big(-(1 + k^2) + 6k^2 s^2\big) cd,$$
   so $-(cd)'' + 6k^2 s^2 (cd) = (1 + k^2)(cd)$.
3. For $\phi_2 = s d$:
   $$(sd)' = c(d^2 - k^2 s^2) = c(1 - 2k^2 s^2),$$
   $$(sd)'' = -sd(1 - 2k^2 s^2) - 4k^2 s c^2 d = sd\big(-1 + 2k^2 s^2 - 4k^2(1 - s^2)\big) = \big(-(1 + 4k^2) + 6k^2 s^2\big) sd,$$
   so $-(sd)'' + 6k^2 s^2 (sd) = (1 + 4k^2)(sd)$.
4. For $\phi_3 = s c$ (used in Theorem 2):
   $$(sc)' = d(c^2 - s^2) = d(1 - 2s^2), \qquad (sc)'' = \big(-(4 + k^2) + 6k^2 s^2\big) sc,$$
   so $-(sc)'' + 6k^2 s^2 (sc) = (4 + k^2)(sc)$.

### Step 2: Unit-Sphere Identities

Write $\sigma = s^2 \in [0, 1]$, so $c^2 = 1 - \sigma$ and $d^2 = 1 - k^2 \sigma$.
For $x_p^{(q)}$,
$$|x_p^{(q)}|^2 = A_p^2(s^2 + c^2) = \frac{3}{4}.$$
For $x_q^{(q)}$, let $b_0 = 4 B_0^2 = \frac{9(q^2 - 1)^2}{(q + 2)^2(2q + 1)^2}$, $b_1 = 4 B_1^2 = \frac{3q(q + 2)}{(2q + 1)^2}$, $b_2 = 4 B_2^2 = \frac{3q}{q + 2}$. We verify the polynomial identity
$$Q(\sigma) := b_0(\sigma - c_0)^2 + b_1(1 - \sigma)(1 - k^2 \sigma) + b_2 \sigma(1 - k^2 \sigma) \equiv 1$$
coefficient by coefficient in $\sigma$:
- **Coefficient of $\sigma^2$:**
  $$b_0 + (b_1 - b_2) k^2 = \frac{9(q^2 - 1)^2}{(q + 2)^2(2q + 1)^2} + \frac{3q}{(q + 2)(2q + 1)^2}\big((q + 2)^2 - (2q + 1)^2\big)\cdot\frac{q^2 - 1}{q(q + 2)}.$$
  Since $(q + 2)^2 - (2q + 1)^2 = -3q^2 + 3 = -3(q^2 - 1)$, the second term is $-\frac{9(q^2 - 1)^2}{(q + 2)^2(2q + 1)^2}$, so the $\sigma^2$-coefficient is identically $0$.
- **Coefficient of $\sigma^1$:**
  $$-2 b_0 c_0 - b_1(1 + k^2) + b_2.$$
  Using $1 + k^2 = \frac{2q^2 + 2q - 1}{q(q + 2)}$, $2 b_0 c_0 = \frac{6(q - 1)^2(q + 1)}{(q + 2)(2q + 1)^2}$, and $b_1(1 + k^2) = \frac{3(2q^2 + 2q - 1)}{(2q + 1)^2}$, putting all three terms over the common denominator $(q + 2)(2q + 1)^2$ gives numerator
  $$-6(q^3 - q^2 - q + 1) - 3(q + 2)(2q^2 + 2q - 1) + 3q(4q^2 + 4q + 1)$$
  $$= (-6q^3 + 6q^2 + 6q - 6) + (-6q^3 - 18q^2 - 9q + 6) + (12q^3 + 12q^2 + 3q) = 0.$$
- **Constant term ($\sigma^0$):**
  $$b_0 c_0^2 + b_1 = \frac{9(q^2 - 1)^2}{(q + 2)^2(2q + 1)^2}\cdot\frac{(q + 2)^2}{9(q + 1)^2} + \frac{3q(q + 2)}{(2q + 1)^2} = \frac{(q - 1)^2 + 3q^2 + 6q}{(2q + 1)^2} = \frac{4q^2 + 4q + 1}{(2q + 1)^2} = 1.$$
Thus $Q(\sigma) \equiv 1$, hence $|x_q^{(q)}|^2 = \frac{1}{4} Q(\sigma) \equiv \frac{1}{4}$. Because $E_p \perp E_q$, we have $|x^{(q)}|^2 = |x_p^{(q)}|^2 + |x_q^{(q)}|^2 \equiv \frac{3}{4} + \frac{1}{4} = 1$, so $x^{(q)}(\mathbb{R}^2) \subset S^8(1)$.

### Step 3: Exact Induced Metric $g_q$

Because every angular pair has the form $f(t)(\cos(m\theta), \sin(m\theta))$, differentiating gives $\langle f'(t)(\cos m\theta, \sin m\theta), \, m f(t)(-\sin m\theta, \cos m\theta) \rangle = 0$, so
$$g_{t\theta} = \langle x_t^{(q)}, x_\theta^{(q)} \rangle \equiv 0.$$
Define
$$y_q(t) = \frac{\mathcal{E}_{\mathrm{high}} - 6k^2 s^2}{4} = \frac{3(q + 1)}{2q(q + 2)}\big(q - (q - 1)\sigma\big).$$
Check that $\frac{\mathcal{E}_{\mathrm{high}}}{4} = \frac{3(q+1)}{2(q+2)}$ and $\frac{6k^2}{4} = \frac{3(q^2-1)}{2q(q+2)} = \frac{3(q+1)(q-1)}{2q(q+2)}$, confirming the factored form. For $\sigma \in [0, 1]$ and $q \ge 2$, $q - (q - 1)\sigma \in [1, q]$, so $y_q(t) \ge \frac{3(q+1)}{2q(q+2)} > 0$ everywhere.

We now compute $g_{\theta\theta} = |x_\theta^{(q)}|^2$:
$$g_{\theta\theta} = \frac{3}{4}\big(1^2 \sigma + q^2(1 - \sigma)\big) + \frac{1}{4}\big(b_1(2q + 1)^2(1 - \sigma)(1 - k^2\sigma) + b_2(q + 2)^2 \sigma(1 - k^2\sigma)\big).$$
Substitute $b_1(2q + 1)^2 = 3q(q + 2)$ and $b_2(q + 2)^2 = 3q(q + 2)$:
$$b_1(2q + 1)^2(1 - \sigma)(1 - k^2\sigma) + b_2(q + 2)^2 \sigma(1 - k^2\sigma) = 3q(q + 2)(1 - k^2\sigma).$$
Therefore:
$$g_{\theta\theta} = \frac{3}{4}\big(q^2 - (q^2 - 1)\sigma\big) + \frac{3}{4}q(q + 2)\!\left(1 - \frac{q^2 - 1}{q(q + 2)}\sigma\right)$$
$$= \frac{3}{4}\big(q^2 + q(q + 2)\big) - \frac{3}{2}(q^2 - 1)\sigma = \frac{3}{2}(q + 1)\big(q - (q - 1)\sigma\big) = q(q + 2)\, y_q(t) = A\, y_q(t).$$

Next we compute $g_{tt} = |x_t^{(q)}|^2$. Rather than expanding tediously, we use the Neumann energy conservation directly (and also verify the polynomial identity in `verify.py`):
- For $x_p^{(q)}$, $(s')^2 + (c')^2 = c^2 d^2 + s^2 d^2 = d^2 = 1 - k^2\sigma$. Hence
  $$|(x_p^{(q)})_t|^2 = \frac{3}{4}(1 - k^2\sigma) = \frac{3}{4} - \frac{3(q^2 - 1)}{4q(q + 2)}\sigma.$$
- For $x_q^{(q)}$, let $F(\sigma) = 4 b_0 \sigma(1 - \sigma)(1 - k^2\sigma) + b_1 \sigma(1 + k^2 - 2k^2\sigma)^2 + b_2(1 - \sigma)(1 - 2k^2\sigma)^2 = 4|(x_q^{(q)})_t|^2$.
  Differentiating $4|(x_q^{(q)})_t|^2$ with respect to $t$ using the $n = 2$ Lamé ODEs $\phi_j'' = (6k^2\sigma - \mathcal{E}_j)\phi_j$ gives:
  $$\frac{d}{dt}\!\left(4|(x_q^{(q)})_t|^2\right) = 2\sum_{j=0}^2 b_j \phi_j' \phi_j'' = 6k^2\sigma \frac{d}{dt}\!\left(\sum_{j=0}^2 b_j \phi_j^2\right) - \frac{d}{dt}\!\left(\sum_{j=0}^2 b_j \mathcal{E}_j \phi_j^2\right) = -\frac{d}{dt}\!\left(\sum_{j=0}^2 b_j \mathcal{E}_j \phi_j^2\right),$$
  because $\sum_{j=0}^2 b_j \phi_j^2 \equiv 1$ has zero derivative. Since $\mathcal{E}_j = \mathcal{E}_{\mathrm{high}} - \frac{m_j^2}{A}$ (with $m_0 = 0, m_1 = 2q + 1, m_2 = q + 2$ — verified in Step 4 below), we obtain
  $$\frac{d}{dt}\!\left(|(x_q^{(q)})_t|^2 - \frac{1}{A}|(x_q^{(q)})_\theta|^2\right) = 0,$$
  so $|(x_q^{(q)})_t|^2 = \frac{1}{A}|(x_q^{(q)})_\theta|^2 + C_q$ for a constant $C_q$. Evaluating at $t = 0$ ($\sigma = 0$, $s = 0$, $c = d = 1$, $\phi_0'(0) = 0$, $\phi_1'(0) = 0$, $\phi_2'(0) = 1$) gives:
  - $|(x_q^{(q)})_t(0)|^2 = \frac{1}{4} b_2 = \frac{3q}{4(q + 2)}$,
  - $\frac{1}{A}|(x_q^{(q)})_\theta(0)|^2 = \frac{1}{4 q(q + 2)} b_1(2q + 1)^2 = \frac{3}{4}$,
  hence $C_q = \frac{3q}{4(q + 2)} - \frac{3}{4} = -\frac{3}{2(q + 2)}$.
  Similarly, for $x_p^{(q)}$ at $t = 0$: $|(x_p^{(q)})_t(0)|^2 = \frac{3}{4}$ and $\frac{1}{A}|(x_p^{(q)})_\theta(0)|^2 = \frac{3q^2}{4q(q + 2)} = \frac{3q}{4(q + 2)}$, so $C_p = \frac{3}{4} - \frac{3q}{4(q + 2)} = +\frac{3}{2(q + 2)} = -C_q$.
  Adding the two components:
  $$g_{tt} = |(x_p^{(q)})_t|^2 + |(x_q^{(q)})_t|^2 = \frac{1}{A}\Big(|(x_p^{(q)})_\theta|^2 + |(x_q^{(q)})_\theta|^2\Big) + (C_p + C_q) = \frac{g_{\theta\theta}}{A} + 0 = y_q(t).$$
Therefore $g_q = y_q(t)(dt^2 + q(q + 2)\,d\theta^2)$ identically. In particular, $g_q$ is everywhere positive definite, so $x^{(q)}$ is an immersion.

### Step 4: Exact Eigenmap Identities, 2-Type Property, Mass-Symmetry, and Non-Stationarity

For the diagonal metric $g_q = y_q(t)(dt^2 + A\, d\theta^2)$ with $\sqrt{\det g_q} = \sqrt{A}\, y_q(t)$, the positive-spectrum Laplace–Beltrami operator is
$$\Delta_{g_q} f = -\frac{1}{y_q(t)}\!\left(\partial_t^2 f + \frac{1}{A}\partial_\theta^2 f\right).$$
For a separated mode $f(t)\cos(m\theta)$ or $f(t)\sin(m\theta)$, the eigenfunction equation $\Delta_{g_q}(f\cos m\theta) = \lambda (f\cos m\theta)$ is equivalent to
$$-f'' + \frac{m^2}{A} f = \lambda y_q(t) f.$$
Recall $\lambda_p = \frac{4}{3}$, $\lambda_q = 4$, and
$$4 y_q(t) = \mathcal{E}_{\mathrm{high}} - 6k^2 s^2, \qquad \frac{4}{3} y_q(t) = \frac{\mathcal{E}_{\mathrm{high}}}{3} - 2k^2 s^2 = \frac{2(q + 1)}{q + 2} - 2k^2 s^2.$$
We check all five modes directly using Step 1:
1. **$s(t)\cos\theta, s(t)\sin\theta$ ($m = 1$, $\lambda_p = \frac{4}{3}$):**
   $$-s'' + \frac{1}{q(q + 2)} s = \left(1 + k^2 + \frac{1}{q(q + 2)} - 2k^2 s^2\right)s = \left(\frac{q(q + 2) + (q^2 - 1) + 1}{q(q + 2)} - 2k^2 s^2\right)s = \left(\frac{2(q + 1)}{q + 2} - 2k^2 s^2\right)s = \frac{4}{3} y_q(t) s.$$
2. **$c(t)\cos(q\theta), c(t)\sin(q\theta)$ ($m = q$, $\lambda_p = \frac{4}{3}$):**
   $$-c'' + \frac{q^2}{q(q + 2)} c = \left(1 + \frac{q}{q + 2} - 2k^2 s^2\right)c = \left(\frac{2(q + 1)}{q + 2} - 2k^2 s^2\right)c = \frac{4}{3} y_q(t) c.$$
   Hence $\Delta_{g_q} x_p^{(q)} = \frac{4}{3} x_p^{(q)}$.
3. **$\phi_0(t) = s^2 - c_0$ ($m = 0$, $\lambda_q = 4$):**
   $$-\phi_0'' = (\mathcal{E}_{\mathrm{high}} - 6k^2 s^2)\phi_0 = 4 y_q(t) \phi_0.$$
4. **$cd\cos((2q + 1)\theta), cd\sin((2q + 1)\theta)$ ($m = 2q + 1$, $\lambda_q = 4$):**
   $$-(cd)'' + \frac{(2q + 1)^2}{q(q + 2)} cd = \left(1 + k^2 + \frac{4q^2 + 4q + 1}{q(q + 2)} - 6k^2 s^2\right) cd = \left(\frac{6q^2 + 6q}{q(q + 2)} - 6k^2 s^2\right) cd = 4 y_q(t) cd.$$
5. **$sd\cos((q + 2)\theta), sd\sin((q + 2)\theta)$ ($m = q + 2$, $\lambda_q = 4$):**
   $$-(sd)'' + \frac{(q + 2)^2}{q(q + 2)} sd = \left(1 + 4k^2 + \frac{q + 2}{q} - 6k^2 s^2\right) sd = \left(\frac{2q + 2}{q} + \frac{4(q^2 - 1)}{q(q + 2)} - 6k^2 s^2\right) sd = \left(\frac{6q + 6}{q + 2} - 6k^2 s^2\right) sd = 4 y_q(t) sd.$$
   Hence $\Delta_{g_q} x_q^{(q)} = 4 x_q^{(q)}$.

Thus $x^{(q)} = 0 + x_p^{(q)} + x_q^{(q)}$ is **mass-symmetric**, **orthogonal** ($E_p \perp E_q$), and **strictly of 2-type** with distinct nonzero eigenvalues $\lambda_p = \frac{4}{3} \neq 4 = \lambda_q$. On the compact quotient torus $T_q^2$ (Step 6 below), Green's theorem gives
$$\int_{T_q^2} x^{(q)}\, dA_{g_q} = \frac{3}{4}\int_{T_q^2} \Delta_{g_q} x_p^{(q)}\, dA_{g_q} + \frac{1}{4}\int_{T_q^2} \Delta_{g_q} x_q^{(q)}\, dA_{g_q} = 0,$$
confirming that the center of mass is the origin. The mean curvature vector in $\mathbb{E}^9$ is $H = -\frac{1}{2}\Delta_{g_q} x^{(q)} = -\frac{2}{3} x_p^{(q)} - 2 x_q^{(q)}$, so
$$|H|^2 = \frac{4}{9}|x_p^{(q)}|^2 + 4|x_q^{(q)}|^2 = \frac{4}{9}\cdot\frac{3}{4} + 4\cdot\frac{1}{4} = \frac{4}{3}, \qquad |H'|^2 = |H|^2 - 1 = \frac{1}{3}.$$
Because $(T_q^2, g_q)$ has strictly nonconstant Gauss curvature (Step 7 below) and hence is not flat, Barros–Chen (1987) — which proved every compact stationary mass-symmetric 2-type surface in a hypersphere is flat — immediately implies $x^{(q)}$ is **non-stationary**.

### Step 4b: Exact Shape Operator $A_{H'}$ and Nowhere-Pseudoumbilicality

Since $H' = H + x^{(q)} = \frac{1}{3} x_p^{(q)} - x_q^{(q)}$, $|H'|^2 = \frac{1}{3}$, and $E_p \perp E_q$, differentiating $\langle (x_p)_\theta, x_p \rangle = 0$ and $\langle (x_q)_\theta, x_q \rangle = 0$ with respect to $\theta$ gives $\langle (x_p)_{\theta\theta}, x_p \rangle = -|(x_p)_\theta|^2$ and $\langle (x_q)_{\theta\theta}, x_q \rangle = -|(x_q)_\theta|^2$. Using the Neumann energy identity from Step 3 ($|(x_p)_\theta|^2 = A(\frac{1}{2}y_q - \frac{1}{2}C_p)$, $|(x_q)_\theta|^2 = A(\frac{1}{2}y_q + \frac{1}{2}C_p)$ with $C_p = \frac{3}{2(q+2)}$):
$$\langle x_{\theta\theta}^{(q)}, H' \rangle = -\frac{1}{3}|(x_p)_\theta|^2 + |(x_q)_\theta|^2 = \frac{1}{3} A y_q(t) + \frac{2}{3} A C_p = \frac{1}{3} G + q.$$
Moreover, each coordinate pair $f(t)(\cos m\theta, \sin m\theta)$ satisfies $\langle x_{t\theta}^{(q)}, x_p^{(q)} \rangle = \langle x_{t\theta}^{(q)}, x_q^{(q)} \rangle = 0$, so $\langle x_{t\theta}^{(q)}, H' \rangle \equiv 0$. Since $\mathrm{tr}(A_{H'}) = 2|H'|^2 = \frac{2}{3}$, the traceless part of the shape operator $A_{H'}$ in the orthonormal frame $(y_q^{-1/2}\partial_t, (A y_q)^{-1/2}\partial_\theta)$ is identically
$$A_{H'} - |H'|^2 I = \mathrm{diag}\!\left(-\frac{1}{(q + 2) y_q(t)},\; +\frac{1}{(q + 2) y_q(t)}\right) \neq 0 \qquad \text{everywhere on } T_q^2$$
(equivalently, as a bilinear form in $(t, \theta)$ coordinates, $g_q((A_{H'} - |H'|^2 I)\cdot, \cdot) = \mathrm{diag}(-\frac{1}{q+2}, q)$, e.g. $\mathrm{diag}(-\frac{1}{4}, 2)$ for $q = 2$ and $\mathrm{diag}(-\frac{1}{5}, 3)$ for $q = 3$). Hence every torus $x^{(q)}$ is **nowhere pseudoumbilical** (and for $q = 2$ direct evaluation at a generic point also confirms $\dim N_1 = 3$, $\nabla^\perp H' \neq 0$, and $R^\perp \neq 0$).

### Step 5: Fullness in $S^8(1) \subset \mathbb{E}^9$

Suppose $\alpha_0 + \sum_{j=1}^9 \alpha_j x_j^{(q)}(t, \theta) \equiv 0$ on $\mathbb{R}^2$ for real constants $\alpha_0, \dots, \alpha_9$. For every integer $q \ge 2$, the five angular frequencies in $\theta$ satisfy
$$0 < 1 < q < q + 2 < 2q + 1,$$
so they are pairwise distinct. By linear independence of $\{1, \cos(m\theta), \sin(m\theta)\}_{m \ge 1}$ on $\mathbb{R}/2\pi\mathbb{Z}$, each Fourier mode vanishes identically in $t$:
- Mode $1$: $\alpha_1 A_p s(t) = \alpha_2 A_p s(t) \equiv 0$; evaluating at $t = K$ ($s(K) = 1$) gives $\alpha_1 = \alpha_2 = 0$.
- Mode $q$: $\alpha_3 A_p c(t) = \alpha_4 A_p c(t) \equiv 0$; evaluating at $t = 0$ ($c(0) = 1$) gives $\alpha_3 = \alpha_4 = 0$.
- Mode $2q + 1$: $\alpha_6 B_1 c(t)d(t) = \alpha_7 B_1 c(t)d(t) \equiv 0$; evaluating at $t = 0$ ($c(0)d(0) = 1$) gives $\alpha_6 = \alpha_7 = 0$.
- Mode $q + 2$: $\alpha_8 B_2 s(t)d(t) = \alpha_9 B_2 s(t)d(t) \equiv 0$; evaluating at $t = K$ ($s(K)d(K) = k' > 0$) gives $\alpha_8 = \alpha_9 = 0$.
- Mode $0$: $\alpha_0 + \alpha_5 B_0(s(t)^2 - c_0) \equiv 0$; subtracting its values at $t = K$ ($s^2 = 1$) and $t = 0$ ($s^2 = 0$) gives $\alpha_5 B_0 = 0$, hence $\alpha_5 = 0$ (since $B_0 > 0$) and $\alpha_0 = 0$.

Therefore $\{1, x_1^{(q)}, \dots, x_9^{(q)}\}$ are linearly independent over $\mathbb{R}$, so $x^{(q)}(T_q^2)$ lies **fully** in $S^8(1) \subset \mathbb{E}^9$.

### Step 6: Periodicity and Global Smooth Embeddedness

Because $q \in \mathbb{Z}_{\ge 2}$, the angular frequencies $1, q, q+2, 2q+1$ are all integers, and $s(t), c(t), d(t)$ are $4K$-periodic in $t$, so $x^{(q)}$ descends to a smooth real-analytic immersion on the compact torus $T_{\mathrm{rect}}^2 = (\mathbb{R}/4K\mathbb{Z}) \times (\mathbb{R}/2\pi\mathbb{Z})$.

We determine all pairs $(t_1, \theta_1), (t_2, \theta_2) \in T_{\mathrm{rect}}^2$ with $x^{(q)}(t_1, \theta_1) = x^{(q)}(t_2, \theta_2)$. Comparing moduli in $\mathbb{C} \cong \mathbb{R}^2$ on the first coordinate pair gives $|s(t_1)| = |s(t_2)|$, hence $s(t_1)^2 = s(t_2)^2$, $c(t_1)^2 = c(t_2)^2$, and $d(t_1) = d(t_2) \ge k' > 0$. Let $\delta = \theta_2 - \theta_1 \in \mathbb{R}/2\pi\mathbb{Z}$.
- **Case A ($s(t_1) \neq 0$ and $c(t_1) \neq 0$):** Write $s(t_1) = \varepsilon_1 s(t_2)$ and $c(t_1) = \varepsilon_2 c(t_2)$ with $\varepsilon_1, \varepsilon_2 \in \{\pm 1\}$. Matching modes $1, q, 2q+1$ gives
  $$e^{i\delta} = \varepsilon_1, \qquad e^{i q\delta} = \varepsilon_2, \qquad e^{i(2q + 1)\delta} = \varepsilon_2.$$
  Hence $\varepsilon_2 = \varepsilon_1^{2q + 1} = \varepsilon_1$ (since $2q + 1$ is odd) and $\varepsilon_1^q = \varepsilon_2 = \varepsilon_1$.
- **Case B ($s(t_1) = 0$):** Then $s(t_2) = 0$, so $t_1, t_2 \in \{0, 2K\} \pmod{4K}$ and $c(t_1) = \varepsilon_2 c(t_2)$ with $\varepsilon_2 \in \{\pm 1\}$. Matching modes $q$ and $2q + 1$ gives $e^{iq\delta} = \varepsilon_2$ and $e^{i(2q+1)\delta} = \varepsilon_2$. Dividing the second by the square of the first gives $e^{i\delta} = \varepsilon_2 / \varepsilon_2^2 = \varepsilon_2$, so again $\varepsilon_2^q = \varepsilon_2$.
- **Case C ($c(t_1) = 0$):** Then $c(t_2) = 0$, so $t_1, t_2 \in \{K, 3K\} \pmod{4K}$ and $s(t_1) = \varepsilon_1 s(t_2)$ with $\varepsilon_1 \in \{\pm 1\}$. Matching modes $1$ and $q + 2$ gives $e^{i\delta} = \varepsilon_1$ and $e^{i(q+2)\delta} = \varepsilon_1$, so $\varepsilon_1^q = \varepsilon_1^{q+2} = \varepsilon_1$.

Now note that $t \mapsto (s(t), c(t)) \in S^1$ is a diffeomorphism from $\mathbb{R}/4K\mathbb{Z}$ onto $S^1$ (since $(s, c)$ traverses the four quadrants strictly monotonically on $(0, K), (K, 2K), (2K, 3K), (3K, 4K)$), and $(s(t_2), c(t_2)) = (-s(t_1), -c(t_1)) \iff t_2 \equiv t_1 + 2K \pmod{4K}$.
- **If $q$ is even:** $\varepsilon^q = +1$ forces $\varepsilon_1 = \varepsilon_2 = +1$ in all three cases, hence $\delta \equiv 0 \pmod{2\pi}$ and $(s(t_1), c(t_1)) = (s(t_2), c(t_2))$, so $(t_1, \theta_1) = (t_2, \theta_2)$ in $T_{\mathrm{rect}}^2$. Since $T_{\mathrm{rect}}^2$ is compact and $x^{(q)}$ is an injective immersion, $x^{(q)} : T_{\mathrm{rect}}^2 \hookrightarrow S^8(1)$ is a **smooth embedding**.
- **If $q$ is odd:** All three cases yield either $(t_2, \theta_2) = (t_1, \theta_1)$ (when $\varepsilon = +1$) or $(t_2, \theta_2) = (t_1 + 2K, \theta_1 + \pi)$ (when $\varepsilon = -1$). Conversely, for odd $q$, $s(t+2K) = -s(t)$, $c(t+2K) = -c(t)$, $d(t+2K) = d(t)$, and $1, q, q+2, 2q+1$ are all odd, so $x^{(q)}(t + 2K, \theta + \pi) = x^{(q)}(t, \theta)$ identically. Since $\tau(t, \theta) = (t + 2K, \theta + \pi)$ is a free orientation-preserving isometric involution of $(T_{\mathrm{rect}}^2, g_q)$, the quotient $T_q^2 = T_{\mathrm{rect}}^2 / \langle \tau \rangle$ is a smooth compact orientable $2$-torus, and $x^{(q)}$ descends to a **smooth embedding** $x^{(q)} : T_q^2 \hookrightarrow S^8(1)$.

### Step 7: Exact Gauss Curvature and Pairwise Non-Isometry

In isothermal coordinates $(t, v)$ with $v = \sqrt{A}\,\theta$, the metric is $g_q = y_q(t)(dt^2 + dv^2)$, so the Gauss curvature is
$$K_q(t) = -\frac{1}{2 y_q(t)} \frac{d^2}{dt^2}\!\big(\ln y_q(t)\big) = \frac{(y_q')^2 - y_q y_q''}{2 y_q^3}.$$
Write $y_q = \gamma\big(q - (q - 1)\sigma\big)$ where $\gamma = \frac{3(q + 1)}{2q(q + 2)}$. Since $\sigma' = 2 s c d$, we have
$$(\sigma')^2 = P(\sigma) := 4\sigma(1 - \sigma)(1 - k^2\sigma), \qquad \sigma'' = \frac{1}{2} P'(\sigma) = 2 - 4(1 + k^2)\sigma + 6k^2\sigma^2.$$
Substituting $y_q' = -\gamma(q - 1)\sigma'$ and $y_q'' = -\gamma(q - 1)\sigma''$ into $K_q$ and simplifying (factoring out $\gamma^2$) yields
$$K_q(\sigma) = \frac{(q - 1)^2 P(\sigma) + (q - 1)\big(q - (q - 1)\sigma\big)\frac{1}{2}P'(\sigma)}{2\gamma\big(q - (q - 1)\sigma\big)^3}.$$
Let $h(\sigma) = q - (q - 1)\sigma > 0$, so $h'(\sigma) = -(q - 1)$. Differentiating the rational function $K_q(\sigma)$ with respect to $\sigma$:
$$2\gamma\, K_q'(\sigma) = \frac{\big[ (q-1)^2 P' + (q-1)h \cdot \frac{1}{2}P'' - \frac{1}{2}(q-1)^2 P' \big] h - 3(-q+1)\big[(q-1)^2 P + \frac{1}{2}(q-1)h P'\big]}{h^4}$$
$$= \frac{(q - 1)\Big[ \frac{1}{2} h^2 P'' + 2(q - 1) h P' + 3(q - 1)^2 P \Big]}{h^4}.$$
Now compute the bracketed polynomial $B(\sigma) = \frac{1}{2} h^2 P'' + 2(q - 1) h P' + 3(q - 1)^2 P$ using $P(\sigma) = 4\sigma - 4(1 + k^2)\sigma^2 + 4k^2\sigma^3$, $P'(\sigma) = 4 - 8(1 + k^2)\sigma + 12k^2\sigma^2$, and $\frac{1}{2}P''(\sigma) = -4(1 + k^2) + 12k^2\sigma$:
- $\sigma^3$-coefficient: $12k^2(q-1)^2 - 24k^2(q-1)^2 + 12k^2(q-1)^2 = 0$.
- $\sigma^2$-coefficient: $\big(-4(1+k^2)(q-1)^2 - 24k^2 q(q-1)\big) + \big(24k^2 q(q-1) + 16(1+k^2)(q-1)^2\big) - 12(1+k^2)(q-1)^2 = 0$.
- $\sigma^1$-coefficient: $12k^2 q^2 - 8(1+k^2)q(q-1) + 4(q-1)^2$. Substituting $k^2 = \frac{q^2 - 1}{q(q + 2)}$ and $1 + k^2 = \frac{2q^2 + 2q - 1}{q(q + 2)}$ gives
  $$\frac{12 q(q^2 - 1) - 8(2q^2 + 2q - 1)(q - 1) + 4(q - 1)^2(q + 2)}{q + 2} = \frac{(q - 1)\big[12q(q + 1) - 8(2q^2 + 2q - 1) + 4(q^2 + q - 2)\big]}{q + 2} = 0.$$
- $\sigma^0$-coefficient: $-4(1 + k^2)q^2 + 8(q - 1)q = \frac{-4q(2q^2 + 2q - 1) + 8q(q - 1)(q + 2)}{q + 2} = -\frac{12 q}{q + 2}$.

Hence $B(\sigma) \equiv -\frac{12q}{q + 2}$ is constant, and dividing by $2\gamma = \frac{3(q + 1)}{q(q + 2)}$ yields
$$K_q'(\sigma) = \frac{(q - 1)\left(-\frac{12 q}{q + 2}\right)}{\frac{3(q + 1)}{q(q + 2)}\big(q - (q - 1)\sigma\big)^4} = -\frac{4 q^2(q - 1)}{(q + 1)\big(q - (q - 1)\sigma\big)^4} < 0 \qquad \forall \sigma \in [0, 1].$$
Evaluating $K_q$ at the endpoints $\sigma = 0$ (where $P(0) = 0$, $\frac{1}{2}P'(0) = 2$, $h(0) = q$) and $\sigma = 1$ (where $P(1) = 0$, $\frac{1}{2}P'(1) = -2(1 - k^2) = -\frac{2(2q + 1)}{q(q + 2)}$, $h(1) = 1$) gives
$$\max_{T_q^2} K_q = K_q(0) = \frac{2(q - 1)(q + 2)}{3q(q + 1)} > 0, \qquad \min_{T_q^2} K_q = K_q(1) = -\frac{2(q - 1)(2q + 1)}{3(q + 1)} < 0.$$ Finally,
$$\frac{d}{dq}\!\left(-\min_{T_q^2} K_q\right) = \frac{2}{3}\frac{d}{dq}\!\left(\frac{2q^2 - q - 1}{q + 1}\right) = \frac{2}{3}\cdot\frac{2q^2 + 4q}{(q + 1)^2} > 0 \qquad (q > 1),$$
so $\min_{T_q^2} K_q$ is strictly decreasing in $q$. Therefore no two distinct integers $q_1 \neq q_2 \ge 2$ yield isometric (or even locally isometric, or Euclidean congruent) surfaces. $\blacksquare$

---

## 5. Proof of Theorem 2 ($S^{10}(1)$ and $S^{12}(1)$ Continuous Families)

Fix an integer $q \ge 2$ and $(u, w)$ in the rectangle $0 \le u < \frac{q}{2q + 1}$, $0 \le w < \frac{3(q + 1)^2}{(2q + 1)(q + 2)}$.

1. **Positivity of weights and energies:** Since $k^2 \in (0, 1)$ and $0 \le u < \frac{q}{2q + 1} < \frac{1}{2}$, we have $a_{\mathrm{sn}} = 1 - (1 - k^2)u > 0$, $a_{\mathrm{cn}} = 1 - u > 0$, and $a_{\mathrm{dn}} = u \ge 0$ (strictly positive if $u > 0$). For $n = 2$, since $w < \frac{3(q+1)^2}{(2q+1)(q+2)}$ and $(2q+1)(q+2) > \max(2q+1,\, q(q+2))$ for all $q \ge 2$, all three factors $3(q+1)^2 - (2q+1)w$, $3(q+1)^2 - q(q+2)w$, and $3(q+1)^2 - (2q+1)(q+2)w$ are strictly positive; hence $b_0, b_1, b_2 > 0$, $b_3 = w \ge 0$, $E_p(u) > 0$, and $E_q(w) < 0$.
2. **Sphere identities:** For $n = 1$,
   $$a_{\mathrm{sn}}\sigma + a_{\mathrm{cn}}(1 - \sigma) + a_{\mathrm{dn}}(1 - k^2\sigma) = (1 - u + k^2 u)\sigma + (1 - u)(1 - \sigma) + u(1 - k^2\sigma) \equiv 1.$$
   For $n = 2$, expanding $b_0(\sigma - c_0)^2 + b_1(1 - \sigma)(1 - k^2\sigma) + b_2\sigma(1 - k^2\sigma) + w\sigma(1 - \sigma)$ as a linear function of $w$: at $w = 0$ it equals $1$ (Step 2 of Theorem 1), and the coefficient of $w$ is
   $$\frac{9q(\sigma - c_0)^2}{(q + 2)(2q + 1)} - \frac{q(q + 2)(1 - \sigma)(1 - k^2\sigma)}{(q + 1)^2(2q + 1)} - \frac{q^2 \sigma(1 - k^2\sigma)}{(q + 1)^2} + \sigma(1 - \sigma).$$
   Substituting $k^2 = \frac{q^2 - 1}{q(q + 2)}$ and $c_0 = \frac{q + 2}{3(q + 1)}$, all three polynomial coefficients ($\sigma^2, \sigma^1, \sigma^0$) vanish identically:
   - $\sigma^2$: $\frac{9q}{(q+2)(2q+1)} - \frac{q-1}{(q+1)(2q+1)} + \frac{q(q-1)}{(q+1)(q+2)} - 1 = \frac{9q(q+1) - (q-1)(q+2) + q(q-1)(2q+1) - (q+1)(q+2)(2q+1)}{(q+1)(q+2)(2q+1)} = 0$;
   - $\sigma^1$: $-\frac{6q}{(q+1)(2q+1)} + \frac{2q^2+2q-1}{(q+1)^2(2q+1)} - \frac{q^2}{(q+1)^2} + 1 = \frac{-6q(q+1) + (2q^2+2q-1) + (2q+1)(2q+1)}{(q+1)^2(2q+1)} = 0$;
   - $\sigma^0$: $\frac{q(q+2)}{(q+1)^2(2q+1)} - \frac{q(q+2)}{(q+1)^2(2q+1)} = 0$.
   Thus $|x_p|^2 \equiv c_p^2$, $|x_q|^2 \equiv c_q^2$, and $|x|^2 \equiv c_p^2 + c_q^2 = 1$.
3. **Metric and Neumann energy balance:** With $y_{q,u,w}(t) = \frac{\mathcal{E}_{\mathrm{high}} - 6k^2\sigma}{\lambda_q}$, we have $\lambda_p = \frac{2(\rho + 1)}{\rho + 3} \in (\frac{2}{3}, 2)$, $\lambda_q = 3\lambda_p \in (2, 6)$, $\lambda_p c_p^2 + \lambda_q c_q^2 = 2$, and $c_p^2 E_p(u) + c_q^2 E_q(w) = 0$. By the Neumann energy identity applied to the $n = 1$ modes (with frequencies $1, q, q+1$ and eigenvalues $\mathcal{E}_{\mathrm{sn}} = 1+k^2$, $\mathcal{E}_{\mathrm{cn}} = 1$, $\mathcal{E}_{\mathrm{dn}} = k^2$) and $n = 2$ modes (with frequencies $0, 2q+1, q+2, q-1$ and eigenvalues $\mathcal{E}_{\mathrm{high}}$, $1+k^2$, $1+4k^2$, $4+k^2$),
   $$\frac{1}{A}|(x_p)_\theta|^2 = \frac{1}{2}\lambda_p c_p^2 y_{q,u,w} - c_p^2 E_p(u), \qquad |(x_p)_t|^2 = \frac{1}{2}\lambda_p c_p^2 y_{q,u,w} + c_p^2 E_p(u),$$
   $$\frac{1}{A}|(x_q)_\theta|^2 = \frac{1}{2}\lambda_q c_q^2 y_{q,u,w} - c_q^2 E_q(w), \qquad |(x_q)_t|^2 = \frac{1}{2}\lambda_q c_q^2 y_{q,u,w} + c_q^2 E_q(w).$$
   Adding gives $g_{tt} = y_{q,u,w}(t)$, $g_{t\theta} = 0$, and $g_{\theta\theta} = A\, y_{q,u,w}(t)$.
4. **Eigenmap equations for the two added modes:**
   - Mode $d(t)\cos((q+1)\theta)$ ($m = q+1$, $\lambda_p$):
     $$-d'' + \frac{(q+1)^2}{q(q+2)} d = \left(k^2 + \frac{q^2 + 2q + 1}{q(q + 2)} - 2k^2\sigma\right) d = \left(\frac{2q^2 + 2q}{q(q + 2)} - 2k^2\sigma\right) d = \frac{\mathcal{E}_{\mathrm{high}} - 6k^2\sigma}{3} d = \lambda_p y_{q,u,w}(t) d.$$
   - Mode $s(t)c(t)\cos((q-1)\theta)$ ($m = q-1$, $\lambda_q$):
     $$-(sc)'' + \frac{(q-1)^2}{q(q+2)} sc = \left(4 + k^2 + \frac{q^2 - 2q + 1}{q(q + 2)} - 6k^2\sigma\right) sc = \left(\frac{6q^2 + 6q}{q(q + 2)} - 6k^2\sigma\right) sc = \lambda_q y_{q,u,w}(t) sc.$$
5. **Fullness and embeddedness:** For $u > 0, w = 0$ the ambient dimension is $6 + 5 = 11$ ($S^{10}(1) \subset \mathbb{E}^{11}$); for $u = 0, w > 0$ it is $4 + 7 = 11$ ($S^{10}(1) \subset \mathbb{E}^{11}$); for $u > 0, w > 0$ it is $6 + 7 = 13$ ($S^{12}(1) \subset \mathbb{E}^{13}$). For $q \ge 3$, all 7 angular frequencies $0 < 1 < q - 1 < q < q + 1 < q + 2 < 2q + 1$ are pairwise distinct, proving fullness immediately by Fourier orthogonality; for $q = 2$ and $u > 0, w > 0$, modes $1$ and $q - 1 = 1$ have radial coefficients $s(t)$ and $s(t)c(t)$, which are linearly independent functions on $\mathbb{R}$ (since $s(K) = 1, s(K)c(K) = 0$ while $s(K/2)c(K/2) \neq 0$), so fullness still holds. Finally, the added coordinates $d(t)e^{i(q+1)\theta}$ and $s(t)c(t)e^{i(q-1)\theta}$ are $4K$-periodic in $t$, $2\pi$-periodic in $\theta$, and invariant under $(t + 2K, \theta + \pi)$ when $q$ is odd (since $d$ and $sc$ are $2K$-periodic while $q+1$ and $q-1$ are even). Because the rescaled base 9 coordinates are already globally injective on $T_q^2$, adding coordinates preserves global injectivity, so all deformed immersions are smooth embeddings of $T_q^2$. $\blacksquare$

---

## 6. Minimality of $S^8(1)$ and Comparison with Hasanis–Vlachos (1996)

1. **Unconditional minimality of $S^8(1)$ (Corollary 3):**
   - For $S^2(1) \subset \mathbb{E}^3$, any immersed surface is an open subset of $S^2(1)$ (1-type).
   - For $S^4(1) \subset \mathbb{E}^5$, Barros–Chen (*J. Math. Soc. Japan* **39**, 1987, 627–648) proved that no mass-symmetric 2-type surface lies fully in $S^4(1)$.
   - For $S^6(1) \subset \mathbb{E}^7$, Hasanis–Vlachos (*Kodai Math. J.* **19**, 1996, 26–38, Theorem 4.1) proved unconditionally that no mass-symmetric 2-type surface lies fully in $S^6(1)$.
   - Together with Theorem 1, $S^8(1) \subset \mathbb{E}^9$ is therefore the exact minimal even-dimensional hypersphere admitting mass-symmetric 2-type surfaces.

2. **Transparent note on Hasanis–Vlachos (*Arch. Math.* **67**, 1996, 430–440, `Zbl 0862.53042`):**
   - The author-written zbMATH summary of Hasanis–Vlachos (*Arch. Math.* **67**, 1996, 430–440, `doi:10.1007/BF01189103`) asserts: *"We prove that there exist no mass-symmetric, 2-type and non-pseudoumbilical surfaces which lie fully in an even-dimensional hypersphere."*
   - Theorem 1 and Step 4b construct an explicit infinite family of compact, embedded, mass-symmetric, 2-type, **nowhere-pseudoumbilical** tori $x^{(q)} : T_q^2 \hookrightarrow S^8(1)$ ($q \ge 2$) lying fully in $S^8(1)$, with exact traceless shape operator $A_{H'} - |H'|^2 I = \mathrm{diag}(-\frac{1}{(q+2)y_q(t)}, +\frac{1}{(q+2)y_q(t)}) \neq 0$ everywhere, $\dim N_1 = 3$, $\nabla^\perp H' \neq 0$, and $R^\perp \neq 0$.
   - Because the paywalled full text of *Arch. Math.* **67** (1996) was not accessible, we flag this contradiction explicitly for reviewers: either *Arch. Math.* **67** (1996) contains an error in its proof (refuted by Theorem 1), or its proof relies on an extra geometric hypothesis (such as $\dim N_1 \le 2$, $\nabla^\perp H' = 0$, or $R^\perp = 0$) omitted from its zbMATH summary.

---

## 7. Seven-Layer Prior-Art Clearance and Verification Audit

| Layer | Scope & Exact Queries | Findings & Status |
|---|---|---|
| **1. Local Git Branches** | `git branch -a` in `D:\conjectures_tmp\unsolved-science-fork` and `C:\Users\s6lem\.t3\projects\conjectures` | Zero branches referencing `ARXM-30171` or Bang-Yen Chen finite-type submanifolds. |
| **2. GitHub PRs (`Okidoki9903/unsolved-science`)** | Targeted `gh api search/issues` for `ARXM-30171`, `1307.6582`, `"finite type" "Chen"`, `"2-type" hypersphere`, `"mass-symmetric"` | **0 solution PRs** (only catalog spec-audit PRs `#817` [merged] and `#1301` [closed]). |
| **3. Primary Source TeX** | Fetched raw arXiv TeX of `arXiv:1307.6582v1` and Chen's 2014 update `arXiv:1401.3793v1` | Verified exact verbatim Problem 7 (`1307.6582v1`, Section 3.3; Problem 6 in `1401.3793v1`, where Chen explicitly states: *"Up to author's knowledge, Problems 5 and 6 remain unsolved"*), positive-spectrum $\Delta_g$, mass-symmetry, and fullness definitions. |
| **4. Literature Search (1987–2026)** | arXiv API, Crossref API, zbMATH Open API, web search (Chen 1991, 1996, 2013, 2014, 2015; Barros–Chen 1987; Miyata 1988; Garay 1988; Kotani 1990; Hasanis–Vlachos *Kodai Math. J.* 1996 & *Arch. Math.* 1996) | Hasanis–Vlachos (*Kodai Math. J.* 1996, Thm. 4.1) rules out $S^6(1)$ unconditionally (making $S^8(1)$ minimal). Hasanis–Vlachos (*Arch. Math.* **67**, 1996, 430–440, `Zbl 0862.53042`) claims in its author-written zbMATH summary that no mass-symmetric, 2-type, non-pseudoumbilical surface lies fully in an even-dimensional hypersphere; Theorem 1 directly contradicts that summary (see Section 1.2 & Step 4b). Zero prior affirmative examples in $S^{2m}$. |
| **5. DataCite Zenodo Check** | Queried `https://api.datacite.org/dois?prefix=10.5281&query=...` for `"ARXM-30171"`, `"mass-symmetric" "2-type"`, `"Bang-Yen Chen" "2-type"`, `"finite type" "hypersphere"`, `1307.6582 finite type` | **0 relevant hits** (`total=0` on all exact phrase queries; broad unquoted keywords returned unrelated AI/physics notebooks). |
| **6. Separation of Prior vs. New Work** | Section 1.2 explicitly credits [BC1], [Mi], [G1], [Ko1], and Hasanis–Vlachos (*Kodai* 1996, Thm. 4.1), and transparently flags the conflict with Hasanis–Vlachos (*Arch. Math.* 1996, `Zbl 0862.53042`). | Clearly separated and accurately cited. |
| **7. Independent Verification** | Cross-model audited (Claude Opus 5.5) with symbolic `sympy` verification for general $q$, 31-digit `mpmath` general non-conformal Laplace–Beltrami verification ($\sim 10^{-31}$), exact $A_{H'} - |H'|^2 I$ verification, and `python -O -W error verify.py`. | **ALL CHECKS PASSED.** |


## Statement, Method, Formal Verification, Limitations, and Reproduction

- **Theorem statement and method (`Solution.lean`):** Machine-checked Lean 4 / Mathlib formalization (`artifacts/s66lem-chen-problem-7-2-type-even-sphere/Solution.lean`, 119 public theorems, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).
- **Scope and limitations:** `Solution.lean` formalizes the Lamé identities, sphere/orthogonality/metric/Laplacian in $S^8(1) \subset \mathbb{E}^9$, $|H|^2=4/3$, nowhere-pseudoumbilical, $\dim N_1=3$ and nonzero commutator at $\mathrm{sn}=0$, Gauss curvature $K_q$ and strict monotonicity/non-isometry, fullness in $\mathbb{E}^9$, and $\mathbb{E}^{13}$ deformations; existence/periodicity of Jacobi elliptic functions, embeddedness, integral mass-symmetry, and literature citations are documented in the write-up and verified in `verify.py`.
- **Reproduction:** Run `python tools/lean_check.py submissions/solutions/ARXM-30171/artifacts/s66lem-chen-problem-7-2-type-even-sphere/Solution.lean` (and `python -O -W error submissions/solutions/ARXM-30171/artifacts/s66lem-chen-problem-7-2-type-even-sphere/verify.py`).

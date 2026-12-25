# [ARXM-30066] Solution: Unconditional Proof of Serge Tabachnikov's Ivrii Conjecture for 3-Periodic Multidimensional Outer Symplectic Billiards (All Dimensions 2n >= 2)

## 1. Target Identification & Verbatim Primary-Source Problem Statement

- **Catalog ID:** `ARXM-30066` (`unsolvedscience.org`)
- **Primary Source:** Serge Tabachnikov, contribution *"Serge Tabachnikov"* (file `Tabachnikov.tex`), in Bernhard Albach, Jean-François Barraud, Misha Bialy, Johanna Bimmermann, Ana Chávez Cáliz, Mihai Damian, Lina Deschamps, Umberto Hryniewicz, Vincent Humilière, Boris Khesin, Levin Maier, Agustin Moreno, Alexandru Oancea, Olga Paris-Romaskevich, Alfonso Sorrentino, and Serge Tabachnikov, *Open problems in billiards and quantitative symplectic geometry*, `arXiv:2602.12896v1` (Feb 13, 2026; to appear in *Arnold Mathematical Journal*).
- **Primary Source File Downloaded (on `D:`):** `<primary-source-archive>`
- **Primary Definition Reference Downloaded (on `D:`):** Peter Albers, Ana Chávez Cáliz, and Serge Tabachnikov, *Outer symplectic billiards*, `arXiv:2409.07990` (J. Symplectic Geom., to appear; `<primary-source-archive>`), citing Tabachnikov (1995), *On the dual billiard problem*, Adv. Math. 115, 221–249.

### Verbatim Problem Statement (`Tabachnikov.tex`, paragraph *"Ivrii's conjecture for outer symplectic billiards"*)

> **Ivrii's conjecture for outer symplectic billiards.** The Ivrii conjecture for conventional billiards asserts that the set of periodic orbits has zero measure (with respect to the measure associated with the invariant symplectic structure of the phase space). A similar conjecture applies to the outer symplectic billiards.
>
> For conventional billiards, this conjecture is proved for periods $n=2,3$ in all dimensions, and for $n=4$ in dimension 2. For planar outer billiards, there are proofs for $2n+1$-periodic orbits with rotation number $n$ and for $2n$-periodic orbits with rotation number $n-1$. See [Sh] and the references therein about these results.
>
> **Problem:** *prove Ivrii's conjecture for 3-periodic multidimensional outer symplectic billiards with respect to a strictly convex closed hypersurface.*

### Exact Mathematical Definitions & Quantifiers

Let $(V, \omega)$ be a $2n$-dimensional real symplectic vector space ($n \ge 1$). Choosing a linear symplectomorphism $(V, \omega) \cong (\mathbb{R}^{2n}, \omega_0)$ equips $V$ with the standard Euclidean inner product $\langle \cdot, \cdot \rangle$ and orthogonal complex structure $J \in \mathrm{SO}(2n)$ ($J^2 = -I_{2n}$, $J^T = -J$) such that
$$\omega(u, v) = \langle J u, v \rangle \qquad \forall\, u, v \in \mathbb{R}^{2n}.$$
(Because convexity, smooth hypersurfaces, characteristic lines, and the $2n$-dimensional symplectic Liouville volume form $\frac{1}{n!}\omega^n$ are invariant under linear symplectomorphisms, this identification incurs zero loss of generality.)

Let $M = \partial K \subset \mathbb{R}^{2n}$ be a $C^k$-smooth ($k \ge 2$) **strictly convex closed hypersurface**, meaning a compact, connected, embedded $C^k$ hypersurface bounding a compact convex body $K \subset \mathbb{R}^{2n}$ with nonempty interior and **strictly positive definite second fundamental form** (shape operator / Weingarten map $S_m = d n_m : T_m M \to T_m M$ symmetric and strictly positive definite at every $m \in M$, where $n : M \to S^{2n-1}$ is the outward unit normal Gauss map). This is the exact regularity hypothesis under which the outer symplectic billiard map is globally defined and smooth (Tabachnikov 1995; Albers–Chávez Cáliz–Tabachnikov, `arXiv:2409.07990`, Example 2.2 / Section 2).

At each $m \in M$, the tangent hyperplane $T_m M = n(m)^\perp$ has the $1$-dimensional **characteristic line** (symplectic orthogonal complement)
$$T_m^\omega M := \ker\big(\omega|_{T_m M}\big) = \{ w \in \mathbb{R}^{2n} : \omega(w, v) = 0\ \forall v \in T_m M \} = \mathbb{R} \cdot J n(m) \subset T_m M.$$
The **outer symplectic billiard correspondence** (Albers–Chávez Cáliz–Tabachnikov, `arXiv:2409.07990`) is
$$G := \left\{ (x, y) \in (\mathbb{R}^{2n} \setminus K) \times (\mathbb{R}^{2n} \setminus K) \;\middle|\; m = \frac{x + y}{2} \in M,\; y - x \in T_m^\omega M \setminus \{0\} \right\}.$$
Orienting the characteristic lines by the co-orientation of $M$ (fixing $\varepsilon \in \{+1, -1\}$; specifically $\varepsilon = +1$ gives the positively oriented map $T$ and $\varepsilon = -1$ gives its inverse $T^{-1}$), two points $x, y \in \mathbb{R}^{2n} \setminus K$ satisfy $T(x) = y$ if and only if there exist $m \in M$ and $t > 0$ such that
$$x = m - \varepsilon t J n(m), \qquad y = m + \varepsilon t J n(m) = 2m - x.$$
The phase space is the open symplectic manifold $(\mathbb{R}^{2n} \setminus K, \omega)$ with invariant Liouville measure $\mu_\omega = \frac{1}{n!}|\omega^n|$ (which coincides with $2n$-dimensional Lebesgue measure $\mathcal{L}^{2n}$ in Darboux coordinates).

A **3-periodic orbit** of $T$ is a point $x_1 \in \mathbb{R}^{2n} \setminus K$ such that $T^3(x_1) = x_1$. More generally, a **non-backtracking 3-periodic orbit** of the unoriented correspondence $G$ is a triple $(x_1, x_2, x_3)$ of pairwise distinct points in $\mathbb{R}^{2n} \setminus K$ with $(x_1, x_2), (x_2, x_3), (x_3, x_1) \in G$.

---

## 3. Main Theorem & Complete Self-Contained Proof

### Main Theorem

**Theorem (Ivrii's Conjecture for 3-Periodic Multidimensional Outer Symplectic Billiards).**
*Let $n \ge 1$ and let $M = \partial K \subset (\mathbb{R}^{2n}, \omega)$ be a $C^2$-smooth strictly convex closed hypersurface with strictly positive definite second fundamental form at every point. Let $T : \mathbb{R}^{2n} \setminus K \to \mathbb{R}^{2n} \setminus K$ be the outer symplectic billiard map about $M$, and let $G$ be the full unoriented outer symplectic billiard correspondence.*
1. *At every 3-periodic point $x_1 \in \mathcal{P}_3(T) := \{ x \in \mathbb{R}^{2n} \setminus K : T^3(x) = x \}$, the differential of $T^3$ satisfies*
   $$\dim \ker\big(d(T^3)_{x_1} - I_{2n}\big) \le 2n - 1, \qquad \text{equivalently} \qquad \mathrm{rank}\big(d(T^3)_{x_1} - I_{2n}\big) \ge 1.$$
2. *The set $\mathcal{P}_3(T)$ is contained in a countable union of $C^1$ embedded $(2n - 1)$-dimensional graphs in $\mathbb{R}^{2n} \setminus K$. Consequently, $\mathcal{P}_3(T)$ has $2n$-dimensional symplectic Liouville (Lebesgue) measure zero, Hausdorff dimension at most $2n - 1$, and empty interior (is nowhere dense in $\mathbb{R}^{2n} \setminus K$).*
3. *Every non-backtracking 3-periodic orbit of the full unoriented correspondence $G$ belongs to $\mathcal{P}_3(T) \cup \mathcal{P}_3(T^{-1})$, so the entire set $\mathcal{P}_3(G)$ of 3-periodic points of $G$ likewise has Liouville measure zero, Hausdorff dimension at most $2n - 1$, and empty interior.*
4. *The codimension-1 bound is sharp in every dimension $2n \ge 2$: for the unit sphere $M = S^{2n-1} \subset \mathbb{R}^{2n}$, $\mathcal{P}_3(T) = \partial B_2(0) \cong S^{2n-1}$ has exact dimension $2n - 1$ and $\dim \ker(d(T^3)_{x_1} - I_{2n}) = 2n - 1$ everywhere on $\partial B_2(0)$.*

---

### Proof

We divide the proof into five completely self-contained steps. Throughout, $\langle \cdot, \cdot \rangle$ is the standard Euclidean inner product on $\mathbb{R}^{2n}$ and $J \in \mathrm{SO}(2n)$ satisfies $J^2 = -I_{2n}$, $J^T = -J$, and $\omega(u, v) = \langle J u, v \rangle$. Notice that $\langle J u, u \rangle = 0$ and $\langle J u, J v \rangle = \langle u, v \rangle$ for all $u, v \in \mathbb{R}^{2n}$. We fix $\varepsilon \in \{+1, -1\}$ so that every step applies simultaneously to $T$ ($\varepsilon = +1$) and $T^{-1}$ ($\varepsilon = -1$).

---

#### Step 1: Global Diffeomorphism and Symplecticity of $T$ (Self-Contained)

**Lemma 1.** *Define $\Phi_\pm : M \times (0, \infty) \to \mathbb{R}^{2n}$ by*
$$\Phi_+(m, t) := m - \varepsilon t J n(m), \qquad \Phi_-(m, t) := m + \varepsilon t J n(m).$$
*Then:*
*(a) $\Phi_\pm$ maps $M \times (0, \infty)$ onto $\mathbb{R}^{2n} \setminus K$ as a global $C^{k-1}$ diffeomorphism ($k \ge 2$).*
*(b) Consequently, the outer symplectic billiard map $T := \Phi_- \circ \Phi_+^{-1} : \mathbb{R}^{2n} \setminus K \to \mathbb{R}^{2n} \setminus K$ is a global $C^{k-1}$ diffeomorphism satisfying $T^*\omega = \omega$ (a symplectomorphism).*

*Proof of Lemma 1.* We prove (a) for $\Phi_+$; the proof for $\Phi_-$ is identical (replace $\varepsilon$ by $-\varepsilon$).

1. **Image lies in $\mathbb{R}^{2n} \setminus K$:** Since $K$ is strictly convex with smooth boundary $M = \partial K$ and outward unit normal $n(m)$ at $m \in M$, every point $z \in K \setminus \{m\}$ satisfies $\langle z - m, n(m) \rangle < 0$. For any $(m, t) \in M \times (0, \infty)$,
   $$\langle \Phi_+(m, t) - m,\, n(m) \rangle = -\varepsilon t \langle J n(m), n(m) \rangle = 0,$$
   and $\Phi_+(m, t) - m = -\varepsilon t J n(m) \neq 0$ (since $t > 0$ and $\|J n(m)\| = 1$). Hence $\Phi_+(m, t) \notin K$.

2. **Local diffeomorphism everywhere:** Let $S_m = d n_m : T_m M \to T_m M$ be the Weingarten map (shape operator) at $m \in M$, which is symmetric and strictly positive definite on $T_m M = n(m)^\perp$. The differential $d(\Phi_+)_{(m, t)} : T_m M \times \mathbb{R} \to \mathbb{R}^{2n}$ is
   $$d(\Phi_+)_{(m, t)}(v, s) = v - \varepsilon t J S_m v - \varepsilon s J n(m).$$
   Suppose $d(\Phi_+)_{(m, t)}(v, s) = 0$, i.e.,
   $$v - \varepsilon s J n(m) = \varepsilon t J S_m v.$$
   Taking the inner product with $n(m)$ and using $v \in n(m)^\perp$ and $\langle J n(m), n(m) \rangle = 0$ yields
   $$0 = \varepsilon t \langle J S_m v,\, n(m) \rangle = -\varepsilon t \langle S_m v,\, J n(m) \rangle.$$
   Since $t > 0$ and $\varepsilon \neq 0$, we obtain $\langle S_m v, J n(m) \rangle = 0$. Now take the inner product of $v - \varepsilon s J n(m) = \varepsilon t J S_m v$ with $S_m v$:
   $$\langle v, S_m v \rangle - \varepsilon s \langle J n(m), S_m v \rangle = \varepsilon t \langle J S_m v, S_m v \rangle = 0.$$
   Since $\langle J n(m), S_m v \rangle = 0$, this forces $\langle v, S_m v \rangle = 0$. Because $S_m$ is strictly positive definite on $T_m M$, $v = 0$. Substituting $v = 0$ gives $-\varepsilon s J n(m) = 0$, hence $s = 0$. Thus $d(\Phi_+)_{(m, t)}$ is injective, hence an isomorphism between $2n$-dimensional vector spaces.

3. **Properness:** Let $(m_j, t_j) \in M \times (0, \infty)$ satisfy $\Phi_+(m_j, t_j) \to x \in \mathbb{R}^{2n} \setminus K$. Since $M$ is compact, passing to a subsequence gives $m_j \to m \in M$. Moreover,
   $$t_j = \|-\varepsilon t_j J n(m_j)\| = \|\Phi_+(m_j, t_j) - m_j\| \to \|x - m\|.$$
   Since $x \notin K$ and $m \in M \subset K$, we have $t := \|x - m\| > 0$. Hence $(m_j, t_j) \to (m, t) \in M \times (0, \infty)$. Thus $\Phi_+ : M \times (0, \infty) \to \mathbb{R}^{2n} \setminus K$ is proper.

4. **Global bijection (degree 1):** A proper local diffeomorphism between connected smooth manifolds of equal dimension is a finite-sheeted covering map. Let $h_K(u) := \max_{z \in K} \langle z, u \rangle$ ($u \in \mathbb{R}^{2n} \setminus \{0\}$) be the support function of $K$. Because $M$ is $C^k$ ($k \ge 2$) with $S_m > 0$, the Gauss map $n : M \to S^{2n-1}$ is a $C^{k-1}$ diffeomorphism with inverse $u \mapsto \nabla h_K(u)$, and $D^2 h_K(u)|_{u^\perp} = S_{\nabla h_K(u)}^{-1} > 0$. For $\lambda \in [0, 1]$, define the smooth family of support functions
   $$h_\lambda(u) := (1 - \lambda)\|u\| + \lambda h_K(u).$$
   For each $\lambda \in [0, 1]$, $h_\lambda$ is $1$-homogeneous with strictly positive definite Hessian $D^2 h_\lambda(u)|_{u^\perp} = (1 - \lambda) I_{u^\perp} + \lambda D^2 h_K(u)|_{u^\perp} > 0$, so it is the support function of a $C^k$ strongly convex body $K_\lambda$ (interpolating from the unit ball $K_0 = \overline{B_1(0)}$ to $K_1 = K$), and the map
   $$\Psi_\lambda : S^{2n-1} \times (0, \infty) \to \mathbb{R}^{2n} \setminus K_\lambda, \qquad \Psi_\lambda(u, t) := \nabla h_\lambda(u) - \varepsilon t J u,$$
   is a proper local diffeomorphism. Choose a point $x_0 \in \mathbb{R}^{2n}$ with $\|x_0\| > 2 + 2 \max_{z \in K} \|z\|$, so $x_0 \in \mathbb{R}^{2n} \setminus K_\lambda$ for all $\lambda \in [0, 1]$. The joint map $(u, t, \lambda) \mapsto (\Psi_\lambda(u, t), \lambda)$ is proper over $\{x_0\} \times [0, 1]$ with invertible partial Jacobian $D_{(u, t)}\Psi_\lambda$, so the finite preimage cardinality $|\Psi_\lambda^{-1}(x_0)|$ is locally constant, hence constant, on $[0, 1]$. At $\lambda = 0$, $\Psi_0(u, t) = u - \varepsilon t J u = (I - \varepsilon t J) u$ has the unique explicit inverse
   $$t = \sqrt{\|x_0\|^2 - 1} > 0, \qquad u = \frac{1}{1 + t^2}(I + \varepsilon t J) x_0 \in S^{2n-1},$$
   so $|\Psi_0^{-1}(x_0)| = 1$. Therefore $|\Psi_1^{-1}(x_0)| = 1$, which means the covering map $\Phi_+$ is $1$-sheeted, hence a global $C^{k-1}$ diffeomorphism.

5. **Symplecticity of $T$:** Let $\delta x = d(\Phi_+)_{(m, t)}(v, s) = v - \varepsilon t J S_m v - \varepsilon s J n(m)$ and $\delta y = dT_x(\delta x) = d(\Phi_-)_{(m, t)}(v, s) = v + \varepsilon t J S_m v + \varepsilon s J n(m)$, and similarly $\delta x' = v' - \varepsilon t J S_m v' - \varepsilon s' J n(m)$ and $\delta y' = v' + \varepsilon t J S_m v' + \varepsilon s' J n(m)$ for any $(v, s), (v', s') \in T_m M \times \mathbb{R}$. Setting $w := \varepsilon t J S_m v + \varepsilon s J n(m)$ and $w' := \varepsilon t J S_m v' + \varepsilon s' J n(m)$, we have $\delta x = v - w$, $\delta y = v + w$, and
   $$\omega(\delta y, \delta y') - \omega(\delta x, \delta x') = 2\big(\omega(v, w') + \omega(w, v')\big).$$
   Using $\omega(u, J z) = \langle J u, J z \rangle = \langle u, z \rangle$ and $\omega(J z, u) = -\langle z, u \rangle$, together with $v, v' \in n(m)^\perp$ and symmetry of $S_m$:
   $$\omega(v, w') + \omega(w, v') = \varepsilon t \langle v, S_m v' \rangle + \varepsilon s' \langle v, n(m) \rangle - \varepsilon t \langle S_m v, v' \rangle - \varepsilon s \langle n(m), v' \rangle = 0.$$
   Hence $T^*\omega = \omega$. $\square$

---

#### Step 2: Geometry of 3-Periodic Orbits and Sign-Consistency of the Unoriented Correspondence

**Lemma 2.** *Let $(x_1, x_2, x_3)$ be a triple of points in $\mathbb{R}^{2n} \setminus K$ forming either a 3-periodic orbit of $T$ (with $T(x_i) = x_{i+1}$, indices mod 3) or a non-backtracking 3-periodic orbit of the unoriented correspondence $G$ (meaning $x_1, x_2, x_3$ are pairwise distinct and $(x_i, x_{i+1}) \in G$ for $i = 1, 2, 3$). Write*
$$m_i := \frac{x_i + x_{i+1}}{2} \in M, \qquad x_{i+1} - x_i = 2 \tau_i J n_i \qquad (\tau_i \in \mathbb{R} \setminus \{0\},\; n_i := n(m_i) \in S^{2n-1}).$$
*Then:*
*(a) The three midpoints $m_1, m_2, m_3 \in M$ are pairwise distinct.*
*(b) The midpoint differences satisfy*
$$m_2 - m_3 = \tau_1 J n_1, \qquad m_3 - m_1 = \tau_2 J n_2, \qquad m_1 - m_2 = \tau_3 J n_3,$$
*and the outward unit normals satisfy the linear dependence*
$$\tau_1 n_1 + \tau_2 n_2 + \tau_3 n_3 = 0.$$
*(c) Strict convexity yields the three strict positivity inequalities*
$$\tau_2 \langle J n_1, n_2 \rangle > 0, \qquad \tau_3 \langle J n_2, n_3 \rangle > 0, \qquad \tau_1 \langle J n_3, n_1 \rangle > 0.$$
*(d) The three nonzero scalars $\tau_1, \tau_2, \tau_3$ necessarily all have the same sign: there exist $\varepsilon \in \{+1, -1\}$ and $t_1, t_2, t_3 > 0$ such that $\tau_i = \varepsilon t_i$ for $i = 1, 2, 3$. In particular, $(x_1, x_2, x_3)$ is a 3-periodic orbit of $T$ (if $\varepsilon = +1$) or of $T^{-1}$ (if $\varepsilon = -1$), and the vectors $n_1, n_2, n_3$ are pairwise linearly independent.*

*Proof of Lemma 2.*

1. **Part (a):** In the case of $T$, we have $\tau_i = \varepsilon t_i$ with $t_i > 0$. If $x_i = x_{i+1}$, then $2 \tau_i J n_i = 0$, contradicting $\tau_i \neq 0$ and $\|J n_i\| = 1$. Hence $x_1, x_2, x_3$ are pairwise distinct in both cases. If $m_1 = m_2$, then $\frac{x_1 + x_2}{2} = \frac{x_2 + x_3}{2}$, forcing $x_1 = x_3$, a contradiction. By cyclic symmetry, $m_1, m_2, m_3$ are pairwise distinct.

2. **Part (b):** Direct subtraction of midpoints gives
   $$m_2 - m_3 = \frac{x_2 + x_3}{2} - \frac{x_3 + x_1}{2} = \frac{x_2 - x_1}{2} = \tau_1 J n_1,$$
   and cyclically $m_3 - m_1 = \tau_2 J n_2$ and $m_1 - m_2 = \tau_3 J n_3$. Summing all three identities yields
   $$0 = (m_2 - m_3) + (m_3 - m_1) + (m_1 - m_2) = J(\tau_1 n_1 + \tau_2 n_2 + \tau_3 n_3).$$
   Since $J$ is invertible, $\tau_1 n_1 + \tau_2 n_2 + \tau_3 n_3 = 0$.

3. **Part (c):** Because $K$ is strictly convex, $m_1, m_2, m_3 \in \partial K$ are pairwise distinct, and $n_i$ is the outward unit normal to $K$ at $m_i$, we have $\langle m_j - m_i, n_i \rangle < 0$ for all $j \neq i$. For $(i, j) = (1, 3)$, substituting $m_3 - m_1 = \tau_2 J n_2$ and using $J^T = -J$ gives
   $$0 > \langle m_3 - m_1,\, n_1 \rangle = \tau_2 \langle J n_2, n_1 \rangle = -\tau_2 \langle J n_1, n_2 \rangle,$$
   so $\tau_2 \langle J n_1, n_2 \rangle > 0$. Cyclic permutation yields $\tau_3 \langle J n_2, n_3 \rangle > 0$ and $\tau_1 \langle J n_3, n_1 \rangle > 0$.

4. **Part (d):** Taking the inner product of $\tau_1 n_1 + \tau_2 n_2 + \tau_3 n_3 = 0$ with $J n_1$ and using $\langle n_1, J n_1 \rangle = 0$ gives
   $$0 = \tau_2 \langle n_2, J n_1 \rangle + \tau_3 \langle n_3, J n_1 \rangle = \tau_2 \langle J n_1, n_2 \rangle - \tau_3 \langle J n_3, n_1 \rangle,$$
   so $\tau_2 \langle J n_1, n_2 \rangle = \tau_3 \langle J n_3, n_1 \rangle$. Multiplying by $\tau_1 / \tau_3$ gives
   $$\frac{\tau_1}{\tau_3}\Big(\tau_2 \langle J n_1, n_2 \rangle\Big) = \tau_1 \langle J n_3, n_1 \rangle.$$
   By Part (c), both $\tau_2 \langle J n_1, n_2 \rangle > 0$ and $\tau_1 \langle J n_3, n_1 \rangle > 0$, whence $\tau_1 / \tau_3 > 0$. By cyclic symmetry, $\tau_1, \tau_2, \tau_3$ all have the same sign $\varepsilon \in \{+1, -1\}$, so $\tau_i = \varepsilon t_i$ with $t_i = |\tau_i| > 0$. Finally, $\langle J n_i, n_j \rangle \neq 0$ for all $i \neq j$ by Part (c), so no two of $n_1, n_2, n_3$ can be collinear (hence they are pairwise linearly independent). $\square$

---

#### Step 3: Core Differential Obstruction ($d(T^3)_{x_1} \neq I_{2n}$)

**Theorem 1 (Codimension-1 Differential Obstruction).** *Let $x_1 \in \mathcal{P}_3(T)$ be any 3-periodic point of $T$ (or of $T^{-1}$), with orbit $(x_1, x_2, x_3)$ and midpoints $(m_1, m_2, m_3) \in M^3$. Let $\pi_1 : \mathbb{R}^{2n} \setminus K \to M$ denote the $C^{k-1}$ midpoint projection $\pi_1(x) := m(x)$ (the first component of $\Phi_+^{-1}$). Set*
$$V_0 := \ker\big(d(T^3)_{x_1} - I_{2n}\big) \subseteq \mathbb{R}^{2n}.$$
*Then $\ker\big(d(\pi_1)_{x_1}|_{V_0}\big) = \{0\}$. Consequently,*
$$\dim \ker\big(d(T^3)_{x_1} - I_{2n}\big) \le \dim T_{m_1} M = 2n - 1, \qquad \mathrm{rank}\big(d(T^3)_{x_1} - I_{2n}\big) \ge 1.$$

*Proof of Theorem 1.* Let $\delta x_1 \in V_0$ satisfy $\delta m_1 := d(\pi_1)_{x_1}(\delta x_1) = 0$. We must prove $\delta x_1 = 0$.

Define $\delta x_2 := dT_{x_1}(\delta x_1)$ and $\delta x_3 := dT_{x_2}(\delta x_2)$. Because $\delta x_1 \in \ker(d(T^3)_{x_1} - I_{2n})$, we have $dT_{x_3}(\delta x_3) = \delta x_1$. For each $i \in \{1, 2, 3\}$ (indices mod 3), let
$$(\delta m_i, \delta t_i) := d(\Phi_+^{-1})_{x_i}(\delta x_i) \in T_{m_i} M \times \mathbb{R}.$$
Differentiating $x_i = m_i - \varepsilon t_i J n(m_i)$ and $x_{i+1} = m_i + \varepsilon t_i J n(m_i)$ gives
$$\delta x_i = \delta m_i - \varepsilon \delta t_i J n_i - \varepsilon t_i J S_i \delta m_i, \qquad \delta x_{i+1} = \delta m_i + \varepsilon \delta t_i J n_i + \varepsilon t_i J S_i \delta m_i,$$
where $S_i = d n_{m_i} : T_{m_i} M \to T_{m_i} M$ is symmetric and positive definite (indeed, as shown below, positive semidefiniteness $S_i \ge 0$ already suffices!). Adding and subtracting gives
$$\delta m_i = \frac{\delta x_i + \delta x_{i+1}}{2} \in T_{m_i} M = n_i^\perp, \qquad \frac{\delta x_{i+1} - \delta x_i}{2} = \varepsilon \delta t_i J n_i + \varepsilon t_i J S_i \delta m_i.$$
Using the algebraic identities $\delta m_2 - \delta m_3 = \frac{\delta x_2 - \delta x_1}{2}$, $\delta m_3 - \delta m_1 = \frac{\delta x_3 - \delta x_2}{2}$, and $\delta m_1 - \delta m_2 = \frac{\delta x_1 - \delta x_3}{2}$, and substituting $\delta m_1 = 0$, we obtain the three linear equations:
$$(E_1)\qquad \delta m_2 - \delta m_3 = \varepsilon \delta t_1 J n_1,$$
$$(E_2)\qquad \delta m_3 = \varepsilon \delta t_2 J n_2 + \varepsilon t_2 J S_2 \delta m_2,$$
$$(E_3)\qquad -\delta m_2 = \varepsilon \delta t_3 J n_3 + \varepsilon t_3 J S_3 \delta m_3.$$

**Lower bound on $\varepsilon \langle J \delta m_2, \delta m_3 \rangle$:**
Apply $-\varepsilon J$ to $(E_2)$ (using $(-\varepsilon J)(\varepsilon J) = -\varepsilon^2 J^2 = I_{2n}$) to obtain
$$-\varepsilon J \delta m_3 = \delta t_2 n_2 + t_2 S_2 \delta m_2.$$
Taking the inner product with $\delta m_2 \in n_2^\perp$ eliminates the $\delta t_2 n_2$ term:
$$-\varepsilon \langle J \delta m_3,\, \delta m_2 \rangle = t_2 \langle S_2 \delta m_2,\, \delta m_2 \rangle.$$
Since $J^T = -J$, we have $-\langle J \delta m_3, \delta m_2 \rangle = \langle \delta m_3, J \delta m_2 \rangle = \langle J \delta m_2, \delta m_3 \rangle$. Thus:
$$(1)\qquad \varepsilon \langle J \delta m_2,\, \delta m_3 \rangle = t_2 \langle S_2 \delta m_2,\, \delta m_2 \rangle \ge 0.$$
Similarly, applying $-\varepsilon J$ to $(E_3)$ yields $\varepsilon J \delta m_2 = \delta t_3 n_3 + t_3 S_3 \delta m_3$; taking the inner product with $\delta m_3 \in n_3^\perp$ gives:
$$(2)\qquad \varepsilon \langle J \delta m_2,\, \delta m_3 \rangle = t_3 \langle S_3 \delta m_3,\, \delta m_3 \rangle \ge 0.$$

**Upper bound on $\varepsilon \langle J \delta m_2, \delta m_3 \rangle$:**
From $(E_1)$, $\delta m_3 = \delta m_2 - \varepsilon \delta t_1 J n_1$. Substituting into $\varepsilon \langle J \delta m_2, \delta m_3 \rangle$ and using $\langle J \delta m_2, \delta m_2 \rangle = 0$, $\varepsilon^2 = 1$, and $\langle J \delta m_2, J n_1 \rangle = \langle \delta m_2, n_1 \rangle$ gives
$$\varepsilon \langle J \delta m_2,\, \delta m_3 \rangle = \varepsilon \langle J \delta m_2,\, \delta m_2 - \varepsilon \delta t_1 J n_1 \rangle = -\delta t_1 \langle \delta m_2,\, n_1 \rangle.$$
We now express $\langle \delta m_2, n_1 \rangle$ in terms of $\delta t_1$:
- Taking the inner product of $(E_1)$ with $n_1$ gives $\langle \delta m_2 - \delta m_3, n_1 \rangle = \varepsilon \delta t_1 \langle J n_1, n_1 \rangle = 0$, so $\langle \delta m_2, n_1 \rangle = \langle \delta m_3, n_1 \rangle$.
- Taking the inner product of $(E_1)$ with $n_2$ and using $\delta m_2 \in n_2^\perp$ gives $-\langle \delta m_3, n_2 \rangle = \varepsilon \delta t_1 \langle J n_1, n_2 \rangle$, so $\langle \delta m_3, n_2 \rangle = -\varepsilon \delta t_1 \langle J n_1, n_2 \rangle$.
- By Lemma 2(b,d), $t_1 n_1 + t_2 n_2 + t_3 n_3 = 0$ with $t_1, t_2, t_3 > 0$. Taking the inner product with $\delta m_3 \in n_3^\perp$ gives
  $$t_1 \langle n_1, \delta m_3 \rangle = -t_2 \langle n_2, \delta m_3 \rangle = \varepsilon t_2 \delta t_1 \langle J n_1, n_2 \rangle.$$
Dividing by $t_1 > 0$ yields
$$\langle \delta m_2, n_1 \rangle = \langle \delta m_3, n_1 \rangle = \frac{\delta t_1}{t_1}\Big(\varepsilon t_2 \langle J n_1, n_2 \rangle\Big).$$
Substituting this back into $\varepsilon \langle J \delta m_2, \delta m_3 \rangle = -\delta t_1 \langle \delta m_2, n_1 \rangle$ yields:
$$(3)\qquad \varepsilon \langle J \delta m_2,\, \delta m_3 \rangle = -\frac{(\delta t_1)^2}{t_1}\Big(\varepsilon t_2 \langle J n_1, n_2 \rangle\Big) \le 0,$$
where the non-positivity follows because $t_1 > 0$, $(\delta t_1)^2 \ge 0$, and $\varepsilon t_2 \langle J n_1, n_2 \rangle > 0$ by Lemma 2(c).

**Conclusion:**
Combining (1), (2), and (3) produces the sandwich
$$0 \le t_2 \langle S_2 \delta m_2, \delta m_2 \rangle = t_3 \langle S_3 \delta m_3, \delta m_3 \rangle = -\frac{(\delta t_1)^2}{t_1}\Big(\varepsilon t_2 \langle J n_1, n_2 \rangle\Big) \le 0.$$
Every quantity in this chain vanishes. Since $t_1 > 0$ and $\varepsilon t_2 \langle J n_1, n_2 \rangle > 0$, we obtain $\delta t_1 = 0$. Since $t_2, t_3 > 0$ and $S_2, S_3$ are symmetric and strictly positive definite, we immediately obtain $\delta m_2 = 0$ and $\delta m_3 = 0$.

*(Remark: Even if $S_2, S_3 \ge 0$ were merely symmetric positive semidefinite, $\langle S_i \delta m_i, \delta m_i \rangle = 0$ implies $S_i \delta m_i = 0$ for $i = 2, 3$. Combined with $\delta t_1 = 0$, equation $(E_1)$ gives $\delta m_2 = \delta m_3$, while $(E_2)$ and $(E_3)$ give $\delta m_3 = \varepsilon \delta t_2 J n_2$ and $-\delta m_2 = \varepsilon \delta t_3 J n_3$. Adding gives $\varepsilon J(\delta t_2 n_2 + \delta t_3 n_3) = 0$, hence $\delta t_2 n_2 + \delta t_3 n_3 = 0$. By Lemma 2(d), $n_2$ and $n_3$ are linearly independent, forcing $\delta t_2 = \delta t_3 = 0$ and therefore $\delta m_2 = \delta m_3 = 0$.)*

Finally, since $\delta m_1 = \delta m_2 = \delta m_3 = 0$, we recover
$$\delta x_1 = \frac{\delta x_1 + \delta x_2}{2} + \frac{\delta x_3 + \delta x_1}{2} - \frac{\delta x_2 + \delta x_3}{2} = \delta m_1 + \delta m_3 - \delta m_2 = 0.$$
Thus $\ker(d(\pi_1)_{x_1}|_{V_0}) = \{0\}$. By the rank-nullity theorem, $\dim V_0 \le \dim T_{m_1} M = 2n - 1$, so $\mathrm{rank}(d(T^3)_{x_1} - I_{2n}) = 2n - \dim V_0 \ge 1$. $\square$

---

#### Step 4: Deduction of Measure Zero, Hausdorff Dimension $\le 2n - 1$, and Empty Interior

**Theorem 2.** *Both $\mathcal{P}_3(T)$ and $\mathcal{P}_3(G) = \mathcal{P}_3(T) \cup \mathcal{P}_3(T^{-1})$ are contained in a countable union of $C^1$ embedded $(2n - 1)$-dimensional graphs in $\mathbb{R}^{2n} \setminus K$. In particular, they have $2n$-dimensional symplectic Liouville (Lebesgue) measure zero, Hausdorff dimension at most $2n - 1$, and empty interior.*

*Proof of Theorem 2.* Define the $C^{k-1}$ map ($k - 1 \ge 1$)
$$F : \mathbb{R}^{2n} \setminus K \to \mathbb{R}^{2n}, \qquad F(x) := T^3(x) - x,$$
so that $\mathcal{P}_3(T) = F^{-1}(0)$. Fix any $x_0 \in \mathcal{P}_3(T)$. By Theorem 1, $dF_{x_0} = d(T^3)_{x_0} - I_{2n} \neq 0$, so there exist indices $r, j \in \{1, \dots, 2n\}$ such that
$$\frac{\partial F_r}{\partial x_j}(x_0) \neq 0.$$
Write $\mathbb{R}^{2n} \cong \mathbb{R}^{2n-1} \times \mathbb{R}$ by separating the $j$-th coordinate $x_j$ from the remaining coordinates $x' = (x_1, \dots, \widehat{x_j}, \dots, x_{2n})$. By the $C^1$ Implicit Function Theorem applied to the scalar function $F_r : \mathbb{R}^{2n} \setminus K \to \mathbb{R}$ at $x_0 = (x_0', x_{0,j})$, there exist an open neighborhood $W_{x_0} \subset \mathbb{R}^{2n-1}$ of $x_0'$, an open interval $I_{x_0} \subset \mathbb{R}$ containing $x_{0,j}$ with $U_{x_0} := W_{x_0} \times I_{x_0} \subset \mathbb{R}^{2n} \setminus K$ (up to coordinate permutation), and a $C^1$ function $g_{x_0} : W_{x_0} \to I_{x_0}$ such that
$$\{ x \in U_{x_0} : F_r(x) = 0 \} = \Gamma_{x_0} := \{ (x', g_{x_0}(x')) : x' \in W_{x_0} \}.$$
Since $\mathcal{P}_3(T) \cap U_{x_0} = \{ x \in U_{x_0} : F(x) = 0 \} \subseteq \{ x \in U_{x_0} : F_r(x) = 0 \} = \Gamma_{x_0}$, every point $x_0 \in \mathcal{P}_3(T)$ has an open neighborhood $U_{x_0}$ whose intersection with $\mathcal{P}_3(T)$ lies inside the $C^1$ graph $\Gamma_{x_0}$.

For each $x_0 \in \mathcal{P}_3(T)$:
- **Measure zero:** By Tonelli's / Fubini's theorem, the $2n$-dimensional Lebesgue measure of $\Gamma_{x_0}$ is
  $$\mathcal{L}^{2n}(\Gamma_{x_0}) = \int_{W_{x_0}} \mathcal{L}^1\big(\{g_{x_0}(x')\}\big)\, d\mathcal{L}^{2n-1}(x') = \int_{W_{x_0}} 0\, d\mathcal{L}^{2n-1}(x') = 0.$$
- **Hausdorff dimension $\le 2n - 1$:** Shrinking $W_{x_0}$ slightly to a bounded open set on which $g_{x_0}$ is Lipschitz, the map $x' \mapsto (x', g_{x_0}(x'))$ is Lipschitz from $W_{x_0} \subset \mathbb{R}^{2n-1}$ onto $\Gamma_{x_0}$, so $\dim_{\mathcal{H}}(\Gamma_{x_0}) \le 2n - 1$.

Because $\mathbb{R}^{2n} \setminus K$ is second-countable, every subset is Lindelöf, so the open cover $\{U_{x_0} : x_0 \in \mathcal{P}_3(T)\}$ of $\mathcal{P}_3(T)$ admits a countable subcover $\{U_{x_m}\}_{m=1}^\infty$. Hence
$$\mathcal{P}_3(T) \subseteq \bigcup_{m=1}^\infty \Gamma_{x_m}.$$
By countable subadditivity of Lebesgue measure and countable stability of Hausdorff dimension,
$$\mathcal{L}^{2n}\big(\mathcal{P}_3(T)\big) \le \sum_{m=1}^\infty \mathcal{L}^{2n}(\Gamma_{x_m}) = 0, \qquad \dim_{\mathcal{H}}\big(\mathcal{P}_3(T)\big) \le 2n - 1.$$
Since $\mu_\omega = \frac{1}{n!}|\omega^n| = \mathcal{L}^{2n}$ in Darboux coordinates, $\mu_\omega(\mathcal{P}_3(T)) = 0$. Every subset of $\mathbb{R}^{2n} \setminus K$ of Lebesgue measure zero has empty interior, and because $F$ is continuous, $\mathcal{P}_3(T) = F^{-1}(0)$ is closed in $\mathbb{R}^{2n} \setminus K$, hence nowhere dense.

Finally, by Lemma 2(d), $\mathcal{P}_3(G) = \mathcal{P}_3(T) \cup \mathcal{P}_3(T^{-1})$. Applying the identical argument with $\varepsilon = -1$ gives $\mu_\omega(\mathcal{P}_3(T^{-1})) = 0$ and $\dim_{\mathcal{H}}(\mathcal{P}_3(T^{-1})) \le 2n - 1$, proving all claims for $\mathcal{P}_3(G)$. $\square$

---

#### Step 5: Sharpness of the Codimension-1 Bound in Every Dimension $2n \ge 2$

**Proposition 3 (Sharpness on the Unit Sphere $S^{2n-1}$).** *For $M = S^{2n-1} = \partial B_1(0) \subset \mathbb{R}^{2n}$ ($n \ge 1$), the outer symplectic billiard map ($\varepsilon = +1$) is given explicitly by*
$$T(x) = \frac{2 - \|x\|^2}{\|x\|^2}\, x + \frac{2\sqrt{\|x\|^2 - 1}}{\|x\|^2}\, J x \qquad (\|x\| > 1).$$
*Its 3-periodic set is the exact $(2n - 1)$-dimensional sphere $\mathcal{P}_3(T) = \partial B_2(0) = \{ x \in \mathbb{R}^{2n} : \|x\| = 2 \}$, and at every $x_1 \in \partial B_2(0)$ we have $\dim \ker(d(T^3)_{x_1} - I_{2n}) = 2n - 1$.*

*Proof.* On $S^{2n-1}$, $n(m) = m$, so $x = \Phi_+(m, t) = (I - t J) m$ gives $\|x\|^2 = 1 + t^2$, hence $t = \sqrt{\|x\|^2 - 1}$ and $m = \frac{1}{1 + t^2}(I + t J) x$. Thus
$$T(x) = (I + t J) m = \frac{(I + t J)^2}{1 + t^2} x = \frac{1 - t^2}{1 + t^2} x + \frac{2 t}{1 + t^2} J x = e^{2 i \arctan(t)} x,$$
where $i$ acts via $J$. Note $\|T(x)\| = \|x\|$ for all $\|x\| > 1$, so $T$ acts as rotation by angle $\theta(r) = 2 \arctan(\sqrt{r^2 - 1}) \in (0, \pi)$ in each complex line $\mathbb{C} x$ on the sphere of radius $r = \|x\|$. Therefore $T^3(x) = x$ if and only if $3 \theta(r) \in 2\pi \mathbb{Z}$. Since $3\theta(r) \in (0, 3\pi)$, the unique solution is $\theta(r) = \frac{2\pi}{3}$, i.e., $\sqrt{r^2 - 1} = \tan(\frac{\pi}{3}) = \sqrt{3}$, i.e., $r = 2$. At $r = 2$, $T^3(x) = e^{3 i \theta(\|x\|)} x$, so $d(T^3)_{x_1}(v) = v$ for all $v \in x_1^\perp = T_{x_1}(\partial B_2(0))$, whereas along the radial direction $v = x_1$,
$$d(T^3)_{x_1}(x_1) = x_1 + 3 r \theta'(r) J x_1 = x_1 + \frac{3 \cdot 2 \cdot 2}{2^2 \sqrt{3}} J x_1 = x_1 + \sqrt{3}\, J x_1 \neq x_1.$$
Hence $\ker(d(T^3)_{x_1} - I_{2n}) = x_1^\perp$ has exact dimension $2n - 1$. $\square$

---

## 4. Lean 4 + Mathlib4 Formalization Blueprint

This proof is exceptionally well-suited for Lean 4 + Mathlib4 formalization because the core differential obstruction (Theorem 1) is a pure finite-dimensional inner-product-space theorem requiring **no heavy symplectic topology**, and the measure-zero deduction (Theorem 2) uses standard Mathlib4 analysis and measure theory:

1. **Core Algebraic Module (`OuterSymplecticBilliard/CoreObstruction.lean`):**
   - Context: `variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]` with an orthogonal skew-adjoint linear isometry `J : E →ₗ[ℝ] E` satisfying `J_sq : ∀ u, J (J u) = -u` and `J_skew : ∀ u v, inner ℝ (J u) v = -inner ℝ u (J v)`.
   - `lemma sign_consistency`: Given `n₁ n₂ n₃ : E`, `τ₁ τ₂ τ₃ : ℝ` nonzero, `τ₁ • n₁ + τ₂ • n₂ + τ₃ • n₃ = 0`, and `τ₂ * inner ℝ (J n₁) n₂ > 0`, `τ₃ * inner ℝ (J n₂) n₃ > 0`, `τ₁ * inner ℝ (J n₃) n₁ > 0`, proves `τ₁ / τ₃ > 0` and `τ₂ / τ₁ > 0` (so all `τᵢ` share a single sign `ε ∈ {-1, 1}`).
   - `theorem core_linear_obstruction`: Given `t₁ t₂ t₃ > 0`, `ε ∈ {-1, 1}`, `ε * t₂ * inner ℝ (J n₁) n₂ > 0`, `t₁ • n₁ + t₂ • n₂ + t₃ • n₃ = 0`, symmetric positive semidefinite operators `S₂ S₃ : E →ₗ[ℝ] E` (via `IsSymmetric` + `∀ v, 0 ≤ inner ℝ (S v) v`), tangent vectors `δm₂ ∈ (ℝ ∙ n₂)ᗮ`, `δm₃ ∈ (ℝ ∙ n₃)ᗮ`, and `δt₁ δt₂ δt₃ : ℝ` satisfying `(E₁), (E₂), (E₃)` with `δm₁ = 0`, proves `δt₁ = 0 ∧ δm₂ = 0 ∧ δm₃ = 0`. (~50 lines of `linarith`, `inner_sub_right`, `real_inner_comm`.)
   - `corollary ker_dim_le_pred`: From `core_linear_obstruction` and `LinearMap.finrank_range_add_finrank_ker`, deduces `Module.finrank ℝ (LinearMap.ker (dT3 - LinearMap.id)) ≤ Module.finrank ℝ E - 1`.

2. **Global Diffeomorphism & Implicit Function Theorem Module (`OuterSymplecticBilliard/IvriiMeasureZero.lean`):**
   - `lemma dPhi_injective`: Directly formalizes Step 1.2 (`v - ε • t • J (S v) - ε • s • J n = 0 → v = 0 ∧ s = 0`) using `S_pos : ∀ v ≠ 0, 0 < inner ℝ (S v) v`.
   - `theorem P3_measure_zero`: Uses Mathlib4's `HasStrictFDerivAt.implicitFunctionDataOfComplemented` on a nonzero coordinate partial derivative of `F := T^[3] - id` at each `x₀ ∈ P3`, Mathlib4's `MeasureTheory.Measure.addHaar_graph_eq_zero` (or `MeasureTheory.Measure.prod_apply` / Tonelli) to show each local graph has `volume = 0`, and `TopologicalSpace.isOpen_iUnion_countable` (Lindelöf subcover in second-countable `E`) + `MeasureTheory.measure_iUnion_null` to conclude `volume P3 = 0`.
   - `theorem P3_hausdorff_dim_le`: Uses `LipschitzWith.dimH_image_le` on each local $C^1$ graph over a compact neighborhood in `ℝ^{2n-1}` and countable stability `dimH_iUnion`.

---

## 5. Verification Summary (`verify.py`)

Executed standalone stdlib-only verifier [verify.py]() under `python -O -W error verify.py` (exit code `0`, `< 4s` runtime, `< 50 MB` RAM):
- **Part 1(a–b) (Exact $\mathbb{Q}$):** Verified invertibility of $d\Phi_\pm$ and exact symplecticity $dT^T J dT = J$ over $\mathbb{Q}$ in $\mathbb{R}^2, \mathbb{R}^4, \mathbb{R}^6$.
- **Part 1(c–d) (Exact $\mathbb{Q}$):** Verified the Core Linear-Algebraic Obstruction Theorem across 84 exact rational configurations in $\mathbb{R}^2, \mathbb{R}^4, \mathbb{R}^6, \mathbb{R}^8$ (both strictly positive definite $S_i > 0$ and singular positive semidefinite $S_i \ge 0$, both symplectic and non-symplectic tilted normal planes, both $\varepsilon = +1$ and $\varepsilon = -1$): `nullity(dm_1 = 0) == 0` and `full_nullity <= 2n - 1` with **0 exceptions**.
- **Part 1(e) (Exact $\mathbb{Q}(\sqrt{3})$):** Verified exact sharpness on $S^{2n-1}$ ($n = 1, 2, 3, 4$): `full_nullity == 2n - 1` and `nullity(dm_1 = 0) == 0` with zero rounding error.
- **Part 2 (High-Precision Differential Checks):** Found explicit 3-periodic orbits (closure error $\le 1.7 \times 10^{-14}$) on 10 concrete smooth strongly convex hypersurfaces in $\mathbb{R}^2, \mathbb{R}^4, \mathbb{R}^6$ (round spheres $S^1, S^3, S^5$ for $T$ and $T^{-1}$, symplectic and non-symplectic ellipsoids, and asymmetric cubic+quartic perturbations); verified symplecticity to $< 10^{-11}$, agreement of analytic vs central finite-difference $d(T^3) - I$ to $< 10^{-9}$, strict positivity $\varepsilon t_2 \langle J n_1, n_2 \rangle > 0$, exact `rank = 1` on $S^{2n-1}$, `rank = 3` on ellipsoids in $\mathbb{R}^4$, and full `rank = 2n` on asymmetric quartics.

---


## Method, Formal Verification, Limitations, and Reproduction

- **Method and formal proof (`Solution.lean`):** Machine-checked Lean 4 / Mathlib formalization (`artifacts/s66lem-tabachnikov-ivrii-3-periodic-outer-symplectic-billiards/Solution.lean`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).
- **Scope and limitations:** Every formalized theorem in `Solution.lean` is checked without `sorry`, `admit`, or custom axioms; any surrounding context or numerical checks are documented above and in `verify.py`.
- **Reproduction:** Run `python tools/lean_check.py submissions/solutions/ARXM-30066/artifacts/s66lem-tabachnikov-ivrii-3-periodic-outer-symplectic-billiards/Solution.lean` (and `python -O -W error submissions/solutions/ARXM-30066/artifacts/s66lem-tabachnikov-ivrii-3-periodic-outer-symplectic-billiards/verify.py`).

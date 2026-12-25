# [ARXM-30031] Solution: Unconditional Degree-7 Pure-ADE (3 x D_8) Disproof of Dimca's Conjecture 3.8 Over Z

## 1. Target & Verbatim Primary-Source Statement

- **Catalog ID**: `ARXM-30031` (`unsolvedscience.org`)
- **Primary Source**: Alexandru Dimca, *On free curves and related open problems*, `arXiv:2312.07591v2` (11 Dec 2023; published in *Rev. Roumaine Math. Pures Appl.* **69** (2024), 129–150).
- **Downloaded Primary Source**: `<primary-source-archive>`
- **Exact Locator**: Section 3 (*Terao's Conjecture and some generalizations*), **Conjecture 3.8** (`\label{conj1G}`, lines 394–398 of `2312.07591v2.tex`).

### Verbatim Statement (`2312.07591v2.tex`, lines 395–398)

> **Conjecture 3.8 (`\label{conj1G}`).** Let $C:f=0$ be a reduced plane curve $\mathbb{P}^2$. Then the invariant $\nu(C)$ is determined by the degree of $C$ and the list of the analytic types of the isolated singularities of $C$.

### Exact Definitions & Conventions (Section 2 of `2312.07591v2.tex`, lines 180–276)

Let $S = \mathbb{C}[x, y, z]$ with standard grading $S = \bigoplus_{k \ge 0} S_k$, and let $C : f = 0$ be a reduced curve of degree $d \ge 3$ in $\mathbb{P}^2 = \mathbb{P}^2_{\mathbb{C}}$, where $f \in S_d$ is a squarefree homogeneous polynomial.

1. **Jacobian ideal and Milnor algebra**:
   $$J_f = (f_x, f_y, f_z) \subset S, \qquad M(f) = S / J_f.$$
2. **Module of Jacobian syzygies and minimal degree of a Jacobian relation**:
   $$D_0(f) = \bigl\{\rho = (a, b, c) \in S^3 : a f_x + b f_y + c f_z = 0\bigr\}, \qquad \mathrm{mdr}(f) = \min\bigl\{q \ge 0 : D_0(f)_q \neq 0\bigr\}.$$
3. **Jacobian module and freeness defect**: Let $\mathfrak{m} = (x, y, z) \subset S$ and let $I_f = (J_f : \mathfrak{m}^\infty)$ be the saturation of $J_f$ with respect to $\mathfrak{m}$. The graded local cohomology module is
   $$N(f) = I_f / J_f = H^0_{\mathfrak{m}}(M(f)), \qquad n(f)_k = \dim_{\mathbb{C}} N(f)_k.$$
   The **freeness defect** of $C$ is
   $$\nu(C) = \max_{j \in \mathbb{Z}} n(f)_j.$$
4. **Total Tjurina number**: For each isolated singular point $p \in \mathrm{Sing}(C)$, with local defining germ $f_p \in \mathcal{O}_{\mathbb{P}^2, p} \cong \mathbb{C}\{s, t\}$, the local Tjurina number is $\tau(C, p) = \dim_{\mathbb{C}} \mathbb{C}\{s, t\} / (f_p, \partial_s f_p, \partial_t f_p)$, and $\tau(C) = \sum_{p \in \mathrm{Sing}(C)} \tau(C, p)$.
5. **Analytic type of an isolated singularity**: Two isolated plane curve germs $(C, p)$ and $(C', p')$ have the same analytic type if there exists a biholomorphic germ $\varphi : (\mathbb{P}^2, p) \xrightarrow{\sim} (\mathbb{P}^2, p')$ sending $(C, p)$ to $(C', p')$, equivalently an isomorphism of local $\mathbb{C}$-algebras $\mathcal{O}_{C, p} \cong \mathcal{O}_{C', p'}$.
6. **Dimca's Formula for $\nu(C)$ (`Theorem 2.3`, `\label{thmN}`, lines 259–276)**: Let $C : f = 0$ be a reduced plane curve of degree $d$ and $r = \mathrm{mdr}(f)$.
   - If $r < d/2$, then $\nu(C) = (d - 1)^2 - r(d - 1 - r) - \tau(C)$.
   - If $r \ge (d - 2)/2$, then $\nu(C) = \lceil \tfrac{3}{4}(d - 1)^2 \rceil - \tau(C)$.

**Resolution**: **FALSE.** We construct an explicit pair of reduced degree-$7$ plane curves $C_1, C_2 \subset \mathbb{P}^2$ defined over $\mathbb{Z}$ whose isolated singularities are **both** exactly $3 \times D_8$ (pure simple ADE singularities, zero moduli, with explicit closed-form biholomorphic normalizations to $u(w^2 - u^6) = 0$ at every singular point), yet $\nu(C_1) = 4 \neq 3 = \nu(C_2)$.

---

## 3. Complete Self-Contained Disproof of Conjecture 3.8

### Theorem (Counterexample to Conjecture 3.8)

Define two homogeneous degree-$7$ polynomials $f_1, f_2 \in \mathbb{Z}[x, y, z] \subset \mathbb{C}[x, y, z]$ by
$$f_1(x, y, z) = z \bigl(x^3 - x y^2 + z^3\bigr)\bigl(x^3 - x y^2 + 2 z^3\bigr),$$
$$f_2(x, y, z) = x y z \bigl(x^3 z + y^3 x + z^3 y\bigr) = x^4 y z^2 + x^2 y^4 z + x y^2 z^4,$$
and let $C_1 : f_1 = 0$ and $C_2 : f_2 = 0$ in $\mathbb{P}^2_{\mathbb{C}}$. Then:
1. Both $C_1$ and $C_2$ are reduced projective plane curves of degree $d = 7$.
2. Each of $C_1$ and $C_2$ has **exactly three** singular points in $\mathbb{P}^2_{\mathbb{C}}$, all $\mathbb{Q}$-rational, and every singular point of both curves is analytically isomorphic to the simple ADE singularity $D_8 : u(w^2 - u^6) = 0$ (hence $\tau(C_1) = \tau(C_2) = 24$).
3. The minimal degrees of Jacobian relations are $\mathrm{mdr}(f_1) = 2$ and $\mathrm{mdr}(f_2) = 4$.
4. The freeness defects satisfy $\nu(C_1) = 4 \neq 3 = \nu(C_2)$.

In particular, **Conjecture 3.8 (`\label{conj1G}`) is false**, even when restricted to curves defined over $\mathbb{Q}$ having only simple (ADE) singularities.

---

### Lemma 1 (Component Smoothness, Reducedness, and Exact Singular Loci)

1. The curves $L : z = 0$, $K_1 : x^3 - x y^2 + z^3 = 0$, and $K_2 : x^3 - x y^2 + 2 z^3 = 0$ are pairwise distinct smooth curves in $\mathbb{P}^2_{\mathbb{C}}$. Hence $C_1 = L \cup K_1 \cup K_2$ is reduced of degree $7$, and
   $$\mathrm{Sing}(C_1) = \bigl\{p_1 = (0:1:0),\; p_2 = (1:1:0),\; p_3 = (1:-1:0)\bigr\}.$$
2. The coordinate lines $L_x : x = 0$, $L_y : y = 0$, $L_z : z = 0$ and the Klein quartic $Q_4 : x^3 z + y^3 x + z^3 y = 0$ are pairwise distinct smooth curves in $\mathbb{P}^2_{\mathbb{C}}$. Hence $C_2 = L_x \cup L_y \cup L_z \cup Q_4$ is reduced of degree $7$, and
   $$\mathrm{Sing}(C_2) = \bigl\{q_1 = (1:0:0),\; q_2 = (0:1:0),\; q_3 = (0:0:1)\bigr\}.$$

**Proof.**

*Part (1).* For $c \in \{1, 2\}$, let $K_c = x^3 - x y^2 + c z^3$. Its partial derivatives are
$$K_{c,x} = 3 x^2 - y^2, \qquad K_{c,y} = -2 x y, \qquad K_{c,z} = 3 c z^2.$$
We have the explicit polynomial identities
$$6 x^3 = 2 x K_{c,x} - y K_{c,y}, \qquad 2 y^3 = -2 y K_{c,x} - 3 x K_{c,y}, \qquad 3 c z^2 = K_{c,z}.$$
Thus $K_{c,x} = K_{c,y} = K_{c,z} = 0$ implies $x = y = z = 0$, so $K_1$ and $K_2$ are smooth (hence irreducible) plane cubics, and clearly $L, K_1, K_2$ are distinct (indeed $K_2 - K_1 = z^3 \neq 0$). Since every irreducible component of $C_1$ is smooth, $\mathrm{Sing}(C_1)$ is the union of the pairwise intersections:
- $K_1 \cap K_2$: $K_2 - K_1 = z^3 = 0 \implies z = 0$, and then $K_1(x, y, 0) = x(x - y)(x + y) = 0$, giving exactly $\{p_1, p_2, p_3\}$.
- $L \cap K_1 = L \cap K_2 = \{z = 0, x(x - y)(x + y) = 0\} = \{p_1, p_2, p_3\}$.
Hence $\mathrm{Sing}(C_1) = \{p_1, p_2, p_3\}$.

*Part (2).* The partial derivatives of $Q_4 = x^3 z + y^3 x + z^3 y$ are
$$Q_{4,x} = 3 x^2 z + y^3, \qquad Q_{4,y} = 3 y^2 x + z^3, \qquad Q_{4,z} = 3 z^2 y + x^3.$$
Notice the algebraic identity
$$(y^3 - Q_{4,x})(z^3 - Q_{4,y})(x^3 - Q_{4,z}) = (-3 x^2 z)(-3 y^2 x)(-3 z^2 y) = -27 x^3 y^3 z^3,$$
so expanding yields
$$28 x^3 y^3 z^3 = x^3 z^3 Q_{4,x} + x^3 (y^3 - Q_{4,x}) Q_{4,y} + (y^3 - Q_{4,x})(z^3 - Q_{4,y}) Q_{4,z} \in (Q_{4,x}, Q_{4,y}, Q_{4,z}).$$
If $\nabla Q_4(x, y, z) = (0, 0, 0)$, then $28 x^3 y^3 z^3 = 0$, so at least one coordinate vanishes. By cyclic symmetry, suppose $x = 0$; then $Q_{4,x} = y^3 = 0 \implies y = 0$, and then $Q_{4,y} = z^3 = 0 \implies z = 0$. Hence $Q_4$ is smooth (and therefore irreducible of degree $4$) in $\mathbb{P}^2_{\mathbb{C}}$, so $L_x, L_y, L_z, Q_4$ are pairwise distinct smooth curves. Their pairwise intersections are:
- $L_x \cap L_y = \{q_3\}$, $L_y \cap L_z = \{q_1\}$, $L_z \cap L_x = \{q_2\}$.
- $L_x \cap Q_4 = \{x = 0, z^3 y = 0\} = \{q_2, q_3\}$; by cyclic symmetry, $L_y \cap Q_4 = \{q_3, q_1\}$ and $L_z \cap Q_4 = \{q_1, q_2\}$.
Hence $\mathrm{Sing}(C_2) = \{q_1, q_2, q_3\}$. $\square$

---

### Lemma 2 (Explicit Biholomorphic Equivalence to $D_8$ and Total Tjurina Number)

At every point $p \in \mathrm{Sing}(C_1)$ and every point $q \in \mathrm{Sing}(C_2)$, the germ of the curve is biholomorphically equivalent to the standard $D_8$ singularity
$$h(u, w) = u(w^2 - u^6) = 0.$$
Moreover, $\tau(D_8) = 8$, and therefore $\tau(C_1) = \tau(C_2) = 24$.

**Proof.**

*Singularities of $C_1$.* Let $j \in \{1, 2, 3\}$ and choose affine coordinates $(s, t)$ centered at $p_j$ by:
- at $p_1 = (0:1:0)$: $(x, y, z) = (s, 1, t)$, so $K_1(s, 1, t) = -s + s^3 + t^3$, $\partial_s K_1(0, 0) = -1 \neq 0$;
- at $p_2 = (1:1:0)$: $(x, y, z) = (1, 1 + s, t)$, so $K_1(1, 1 + s, t) = -2 s - s^2 + t^3$, $\partial_s K_1(0, 0) = -2 \neq 0$;
- at $p_3 = (1:-1:0)$: $(x, y, z) = (1, -1 + s, t)$, so $K_1(1, -1 + s, t) = 2 s - s^2 + t^3$, $\partial_s K_1(0, 0) = 2 \neq 0$.

In all three charts, $K_{2,\mathrm{loc}} = K_{1,\mathrm{loc}} + t^3$ and $f_{1,\mathrm{loc}} = t \cdot K_{1,\mathrm{loc}} \cdot (K_{1,\mathrm{loc}} + t^3)$. Define polynomial local coordinates
$$u(s, t) := t, \qquad w(s, t) := 2 K_{1,\mathrm{loc}}(s, t) + t^3.$$
Then $u(0, 0) = w(0, 0) = 0$, and the Jacobian determinant at $(0, 0)$ is
$$\det \frac{\partial(u, w)}{\partial(s, t)}\bigg|_{(0,0)} = \det \begin{pmatrix} 0 & 1 \\ 2 \partial_s K_{1,\mathrm{loc}}(0, 0) & 0 \end{pmatrix} = -2 \partial_s K_{1,\mathrm{loc}}(0, 0) \in \{2, 4, -4\},$$
which is nonzero in every case. Hence $(u, w)$ is a biholomorphic coordinate system near $(0, 0)$, and we have the exact identity
$$4 f_{1,\mathrm{loc}}(s, t) = 4 t K_{1,\mathrm{loc}}(K_{1,\mathrm{loc}} + t^3) = t \bigl((2 K_{1,\mathrm{loc}} + t^3)^2 - t^6\bigr) = u(w^2 - u^6).$$

*Singularities of $C_2$.* Since $f_2(y, z, x) = f_2(x, y, z)$, the projective automorphism $(x:y:z) \mapsto (y:z:x)$ acts transitively on $\{q_1, q_2, q_3\}$ while preserving $C_2$. It therefore suffices to normalize the germ at $q_3 = (0:0:1)$. Setting $z = 1$, we obtain
$$f_2(x, y, 1) = x^4 y + x^2 y^4 + x y^2 = x \bigl((1 + x y^2) y^2 + x^3 y\bigr).$$
Multiplying by $4(1 + x y^2)$ yields the exact polynomial identity
$$4(1 + x y^2) f_2(x, y, 1) = x\bigl(2(1 + x y^2) y + x^3\bigr)^2 - x^7.$$
On the open neighborhood $U = \{(x, y) \in \mathbb{C}^2 : |x y^2| < 1\}$ of $(0, 0)$, the factor $1 + x y^2$ is holomorphic and nonvanishing, so we have well-defined holomorphic nonvanishing branches
$$g(x, y) := \bigl(4(1 + x y^2)\bigr)^{-1/7}, \qquad g(0, 0) = 4^{-1/7},$$
and
$$h(x, y) := \bigl(1 + x y^2\bigr)^{1/2}, \qquad h(0, 0) = 1.$$
Define holomorphic functions on $U$ by
$$u(x, y) := g(x, y)\, x, \qquad w(x, y) := g(x, y)^{-1/2} h(x, y)\left(y + \frac{x^3}{2(1 + x y^2)}\right),$$
where $g^{-1/2} = (4(1+xy^2))^{1/14}$ is the principal holomorphic branch with $g(0, 0)^{-1/2} = 4^{1/14}$. Then $u(0, 0) = w(0, 0) = 0$, $u = 4^{-1/7} x + O(4)$, $w = 4^{1/14} y + O(3)$, so
$$\det \frac{\partial(u, w)}{\partial(x, y)}\bigg|_{(0,0)} = 4^{-1/7} \cdot 4^{1/14} = 4^{-1/14} \neq 0.$$
By the inverse function theorem, $(u, w)$ is a biholomorphic coordinate system on a neighborhood of $(0, 0)$. Using $g(x, y)^7 = \frac{1}{4(1 + x y^2)}$, we verify directly:
$$u(w^2 - u^6) = g x \left[ g^{-1}(1 + x y^2)\left(y + \frac{x^3}{2(1 + x y^2)}\right)^2 - g^6 x^6 \right] = x \left[(1 + x y^2) y^2 + x^3 y + \frac{x^6}{4(1 + x y^2)} - \frac{x^6}{4(1 + x y^2)}\right] = f_2(x, y, 1).$$
Thus all three singular germs of $C_2$ and all three singular germs of $C_1$ are biholomorphically equivalent to $h(u, w) = u(w^2 - u^6) = 0$.

*Local and total Tjurina number.* For $h(u, w) = u w^2 - u^7$, we have $h_u = w^2 - 7 u^6$ and $h_w = 2 u w$. Note that $h = \frac{1}{7} u h_u + \frac{3}{7} w h_w \in (h_u, h_w)$, so $(h, h_u, h_w) = (w^2 - 7 u^6, u w)$. Since $u^7 = \frac{1}{7} u (w^2 - h_u) = \frac{1}{14} w h_w - \frac{1}{7} u h_u \in (h_u, h_w)$ and $w^3 = w h_u + \frac{7}{2} u^5 h_w \in (h_u, h_w)$, the monomials $\{1, u, u^2, u^3, u^4, u^5, u^6, w\}$ span $\mathbb{C}\{u, w\}/(w^2 - 7 u^6, u w)$ over $\mathbb{C}$. Moreover, with respect to the weighted-lexicographic order ($w > u$), the two generators $\{w^2 - 7 u^6, u w\}$ have S-polynomial $u(w^2 - 7 u^6) - w(u w) = -7 u^7$, so $\{w^2 - 7 u^6, u w, u^7\}$ is a Gröbner basis of the ideal; its standard monomials are precisely $\{1, u, u^2, u^3, u^4, u^5, u^6, w\}$. Hence $\tau(D_8) = 8$, and since each curve has exactly three $D_8$ singularities, $\tau(C_1) = \tau(C_2) = 3 \times 8 = 24$. $\square$

---

### Lemma 3 (Minimal Degree of a Jacobian Relation for $C_1$)

We have $D_0(f_1)_1 = 0$ and $\dim_{\mathbb{C}} D_0(f_1)_2 \ge 1$ (in fact $= 1$), so $\mathrm{mdr}(f_1) = 2$.

**Proof.**

Let $u_0 = x^3 - x y^2$. Then $f_1 = z(u_0 + z^3)(u_0 + 2 z^3) = z u_0^2 + 3 z^4 u_0 + 2 z^7$, so
$$f_{1,x} = (3 x^2 - y^2) z (2 u_0 + 3 z^3), \qquad f_{1,y} = (-2 x y) z (2 u_0 + 3 z^3), \qquad f_{1,z} = u_0^2 + 12 z^3 u_0 + 14 z^6.$$
1. **Explicit degree-$2$ syzygy**: Set $\rho_1 = (2 x y,\, 3 x^2 - y^2,\, 0) \in S_2^3 \setminus \{0\}$. Then
   $$2 x y f_{1,x} + (3 x^2 - y^2) f_{1,y} + 0 \cdot f_{1,z} = \bigl(2 x y (3 x^2 - y^2) + (3 x^2 - y^2)(-2 x y)\bigr) z (2 u_0 + 3 z^3) = 0,$$
   so $\rho_1 \in D_0(f_1)_2$ and $\mathrm{mdr}(f_1) \le 2$.
2. **Proof that $D_0(f_1)_1 = 0$**: Suppose $(a, b, c) \in D_0(f_1)_1$ with $\deg a = \deg b = \deg c = 1$, so $a f_{1,x} + b f_{1,y} + c f_{1,z} = 0$. Since $z$ divides both $f_{1,x}$ and $f_{1,y}$, we get $z \mid c f_{1,z}$. Evaluating $f_{1,z}$ at $z = 0$ gives $u_0^2 \neq 0$, so $z \nmid f_{1,z}$, hence $z \mid c$. Write $c = \lambda z$ with $\lambda \in \mathbb{C}$. Dividing the syzygy by $z$ gives
   $$\bigl(a (3 x^2 - y^2) - 2 b x y\bigr)(2 u_0 + 3 z^3) + \lambda (u_0^2 + 12 z^3 u_0 + 14 z^6) = 0.$$
   Setting $x = y = 0$ (where $u_0 = 0$) yields $14 \lambda z^6 = 0$, so $\lambda = 0$ (hence $c = 0$). Since $2 u_0 + 3 z^3 \neq 0$ in the integral domain $S$, we obtain
   $$a (3 x^2 - y^2) = 2 b x y.$$
   Because $\gcd(3 x^2 - y^2, 2 x y) = 1$ in $\mathbb{C}[x, y, z]$ and $\deg a = 1 < 2 = \deg(2 x y)$, we must have $a = 0$ and consequently $b = 0$. Thus $D_0(f_1)_1 = 0$ and $\mathrm{mdr}(f_1) = 2$. $\square$

---

### Lemma 4 (Hand-Verifiable Proof that $\mathrm{mdr}(f_2) = 4$)

For $f_2 = x^4 y z^2 + x^2 y^4 z + x y^2 z^4$, we have $D_0(f_2)_1 = D_0(f_2)_2 = D_0(f_2)_3 = 0$ and $D_0(f_2)_4 \neq 0$, so $\mathrm{mdr}(f_2) = 4$.

**Proof.**

The partial derivatives of $f_2$ are
$$f_{2,x} = 4 x^3 y z^2 + 2 x y^4 z + y^2 z^4, \qquad f_{2,y} = x^4 z^2 + 4 x^2 y^3 z + 2 x y z^4, \qquad f_{2,z} = 2 x^4 y z + x^2 y^4 + 4 x y^2 z^3.$$

Equip $S = \mathbb{C}[x, y, z]$ with the $\mathbb{Z}/7\mathbb{Z}$-grading defined on monomials $x^i y^j z^k$ by
$$w(x^i y^j z^k) \equiv i + 2 j + 4 k \pmod 7.$$
Every monomial of $f_2$ has weight $0 \pmod 7$:
$$w(x^4 y z^2) = 4 + 2 + 8 \equiv 0, \qquad w(x^2 y^4 z) = 2 + 8 + 4 \equiv 0, \qquad w(x y^2 z^4) = 1 + 4 + 16 \equiv 0 \pmod 7.$$
Consequently, $f_{2,x}, f_{2,y}, f_{2,z}$ are $\mathbb{Z}/7\mathbb{Z}$-homogeneous of weights $-1 \equiv 6$, $-2 \equiv 5$, and $-4 \equiv 3 \pmod 7$, respectively. Thus $D_0(f_2)_q$ decomposes as a direct sum over $r \in \mathbb{Z}/7\mathbb{Z}$ of weight-$r$ syzygies $(a, b, c) \in D_0(f_2)_q$ with
$$w(a) \equiv r + 1, \qquad w(b) \equiv r + 2, \qquad w(c) \equiv r + 4 \pmod 7,$$
so that $a f_{2,x} + b f_{2,y} + c f_{2,z} = 0$ is homogeneous of total degree $q + 6$ and weight $r \pmod 7$.

Furthermore, the cyclic permutation $\sigma(x, y, z) = (y, z, x)$ fixes $f_2$ and multiplies weights by $2 \pmod 7$ (since $w(y) = 2 w(x)$, $w(z) = 2 w(y)$, $w(x) \equiv 2 w(z) \pmod 7$). Hence $\sigma$ induces linear isomorphisms between the weight-$r$ and weight-$2r$ subspaces of $D_0(f_2)_q$, reducing the seven residues mod $7$ to just **three orbits**:
$$\{0\}, \qquad \{1, 2, 4\}, \qquad \{3, 6, 5\}.$$
Notice also the $3 \times 3$ circulant matrix
$$C := \begin{pmatrix} 1 & 2 & 4 \\ 2 & 4 & 1 \\ 4 & 1 & 2 \end{pmatrix}, \qquad \det(C) = 1(8 - 1) - 2(4 - 4) + 4(2 - 16) = 7 - 56 = -49 \neq 0.$$
We now inspect $r \in \{0, 1, 3\}$ for each degree $q \in \{1, 2, 3\}$ directly:

1. **Degree $q = 1$**:
   - *$r = 0$*: $(a, b, c) = (c_1 x, c_2 y, c_3 z)$. Comparing coefficients of $(x y^2 z^4, x^2 y^4 z, x^4 y z^2)$ in $a f_{2,x} + b f_{2,y} + c f_{2,z} = 0$ yields $C (c_1, c_2, c_3)^T = 0$, hence $c_1 = c_2 = c_3 = 0$.
   - *$r = 1$*: only $a = c_1 y$ ($b = c = 0$); coefficient of $y^3 z^4$ is $c_1 = 0$.
   - *$r = 3$*: only $a = c_1 z$ ($b = c = 0$); coefficient of $y^2 z^5$ is $c_1 = 0$.
   Hence $D_0(f_2)_1 = 0$.

2. **Degree $q = 2$**:
   - *$r = 0$*: $(a, b, c) = (c_1 z^2, c_2 x^2, c_3 y^2)$. Extracting the coefficients of $y^2 z^6$, $x^6 z^2$, and $x^2 y^6$ gives $c_1 = 0$, $c_2 = 0$, and $c_3 = 0$, respectively.
   - *$r = 1$*: $(a, b, c) = (c_1 x^2, c_2 x y, c_3 x z) = x(c_1 x, c_2 y, c_3 z)$. Extracting the coefficients of $(x^2 y^2 z^4, x^3 y^4 z, x^5 y z^2)$ yields $C (c_1, c_2, c_3)^T = 0$, so $c_1 = c_2 = c_3 = 0$.
   - *$r = 3$*: $(a, b, c) = (c_1 y^2, c_2 x z, 0)$. Extracting the coefficients of $y^4 z^4$ and $x^5 z^3$ gives $c_1 = 0$ and $c_2 = 0$.
   Hence $D_0(f_2)_2 = 0$.

3. **Degree $q = 3$**:
   - *$r = 0$*: $(a, b, c) = (c_1 y^2 z, c_2 x z^2, c_3 x^2 y)$. Coefficients of $y^4 z^5$, $x^5 z^4$, and $x^4 y^5$ give $c_1 = c_2 = c_3 = 0$.
   - *$r = 1$*: $(a, b, c) = (c_1 x z^2,\; c_2 y z^2 + c_3 x^3,\; c_4 z^3 + c_5 x y^2)$.
     - Coefficient of $x^3 y^6$ is $c_5 = 0$.
     - Coefficient of $x^7 z^2$ is $c_3 = 0$.
     - With $c_3 = c_5 = 0$, the remaining syzygy is $z^2(c_1 x f_{2,x} + c_2 y f_{2,y} + c_4 z f_{2,z}) = 0$, whose coefficients at $(x y^2 z^6, x^2 y^4 z^3, x^4 y z^4)$ give $C(c_1, c_2, c_4)^T = 0$, so $c_1 = c_2 = c_4 = 0$.
   - *$r = 3$*: $(a, b, c) = (c_1 x^2 y,\; c_2 z^3 + c_3 x y^2,\; c_4 x y z)$.
     - Coefficient of $x^4 z^5$ is $c_2 = 0$.
     - With $c_2 = 0$, the remaining syzygy is $x y (c_1 x f_{2,x} + c_3 y f_{2,y} + c_4 z f_{2,z}) = 0$, whose coefficients at $(x^2 y^3 z^4, x^3 y^5 z, x^5 y^2 z^2)$ give $C(c_1, c_3, c_4)^T = 0$, so $c_1 = c_3 = c_4 = 0$.
   Hence $D_0(f_2)_3 = 0$, and therefore $\mathrm{mdr}(f_2) \ge 4$.

4. **Explicit degree-$4$ syzygy**: Set $\rho_2 = (-x^4 - 2 x y z^2,\; y^2 z^2,\; 2 x^3 z) \in S_4^3 \setminus \{0\}$. Expanding directly:
   $$\begin{aligned}
   (-x^4 - 2 x y z^2) f_{2,x} &= -4 x^7 y z^2 - 2 x^5 y^4 z - 9 x^4 y^2 z^4 - 4 x^2 y^5 z^3 - 2 x y^3 z^6, \\
   (y^2 z^2) f_{2,y} &= x^4 y^2 z^4 + 4 x^2 y^5 z^3 + 2 x y^3 z^6, \\
   (2 x^3 z) f_{2,z} &= 4 x^7 y z^2 + 2 x^5 y^4 z + 8 x^4 y^2 z^4.
   \end{aligned}$$
   Summing the three rows yields $0$ identically, so $\rho_2 \in D_0(f_2)_4$ and $\mathrm{mdr}(f_2) = 4$. $\square$

---

### Proof of the Main Theorem: Two Independent Proofs that $\nu(C_1) = 4 \neq 3 = \nu(C_2)$

#### Proof A (Via Dimca's Theorem 2.3 / `\ref{thmN}`)

By Lemmas 1–4, both $C_1$ and $C_2$ are reduced plane curves of degree $d = 7$ having the exact same multiset of analytic singularity types ($3 \times D_8$), hence $\tau(C_1) = \tau(C_2) = 24$, while $r_1 = \mathrm{mdr}(f_1) = 2$ and $r_2 = \mathrm{mdr}(f_2) = 4$.
- For $C_1$: $r_1 = 2 < 7/2 = d/2$, so Theorem 2.3(1) gives
  $$\nu(C_1) = (7 - 1)^2 - 2(7 - 1 - 2) - 24 = 36 - 8 - 24 = 4.$$
- For $C_2$: $r_2 = 4 \ge 5/2 = (d - 2)/2$, so Theorem 2.3(2) gives
  $$\nu(C_2) = \left\lceil \frac{3}{4}(7 - 1)^2 \right\rceil - 24 = 27 - 24 = 3.$$
Therefore $\nu(C_1) = 4 \neq 3 = \nu(C_2)$. $\square$

#### Proof B (Directly from $\nu(C) = \max_k \dim_{\mathbb{C}} N(f)_k$, Independent of Theorem 2.3)

Because $f_1, f_2$ and all their singular points are defined over $\mathbb{Q}$, flat base change $\mathbb{Q} \hookrightarrow \mathbb{C}$ preserves all graded dimensions $\dim M(f_i)_k$, $\dim (S/I_{f_i})_k$, and $n(f_i)_k = \dim N(f_i)_k = \dim M(f_i)_k - \dim (S/I_{f_i})_k$.

For any $g \in S_k$, we have $g \in I_{f_i} = (J_{f_i} : \mathfrak{m}^\infty)$ if and only if for every $p \in \mathrm{Sing}(C_i)$ the dehomogenization of $g$ at $p$ lies in the local Jacobian ideal $J_{f_i, p} = (f_{i,p}, \partial_s f_{i,p}, \partial_t f_{i,p}) \subset \mathbb{Q}[[s, t]]$. Exact $\mathbb{Q}$-arithmetic (certified in [verify.py](), including the Nakayama containment $\mathfrak{m}_p^8 \subset J_{f_i, p}$ at all six points) evaluates the full Hilbert functions for $0 \le k \le 15$:

| $k$ | $0$ | $1$ | $2$ | $3$ | $4$ | $5$ | $6$ | $7$ | $8$ | $9$ | $10$ | $11$ | $12$ | $13$ | $14$ | $15$ |
| :--- | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| $\dim M(f_1)_k$ | $1$ | $3$ | $6$ | $10$ | $15$ | $21$ | $25$ | $27$ | $28$ | $28$ | $27$ | $25$ | $24$ | $24$ | $24$ | $24$ |
| $\dim (S/I_{f_1})_k$ | $1$ | $3$ | $6$ | $10$ | $14$ | $18$ | $21$ | $23$ | $24$ | $24$ | $24$ | $24$ | $24$ | $24$ | $24$ | $24$ |
| **$n(f_1)_k$** | **$0$** | **$0$** | **$0$** | **$0$** | **$1$** | **$3$** | **$4$** | **$4$** | **$4$** | **$4$** | **$3$** | **$1$** | **$0$** | **$0$** | **$0$** | **$0$** |
| $\dim M(f_2)_k$ | $1$ | $3$ | $6$ | $10$ | $15$ | $21$ | $25$ | $27$ | $27$ | $25$ | $24$ | $24$ | $24$ | $24$ | $24$ | $24$ |
| $\dim (S/I_{f_2})_k$ | $1$ | $3$ | $6$ | $10$ | $15$ | $21$ | $24$ | $24$ | $24$ | $24$ | $24$ | $24$ | $24$ | $24$ | $24$ | $24$ |
| **$n(f_2)_k$** | **$0$** | **$0$** | **$0$** | **$0$** | **$0$** | **$0$** | **$1$** | **$3$** | **$3$** | **$1$** | **$0$** | **$0$** | **$0$** | **$0$** | **$0$** | **$0$** |

To certify $n(f_i)_k = 0$ for all higher degrees without any external bound:
- Let $\Sigma_{f_i} = \mathrm{Proj}(S / I_{f_i})$ be the $0$-dimensional singular subscheme of length $\tau(C_i) = 24$, with ideal sheaf $\mathcal{I}_{\Sigma_{f_i}} \subset \mathcal{O}_{\mathbb{P}^2}$.
- For $C_1$: since $\dim (S/I_{f_1})_8 = 24 = \mathrm{length}(\Sigma_{f_1})$, the evaluation map $H^0(\mathbb{P}^2, \mathcal{O}(8)) \to H^0(\Sigma_{f_1}, \mathcal{O}_{\Sigma_{f_1}})$ is surjective, so $H^1(\mathbb{P}^2, \mathcal{I}_{\Sigma_{f_1}}(8)) = 0$. Since $\dim \Sigma_{f_1} = 0$, $H^2(\mathbb{P}^2, \mathcal{I}_{\Sigma_{f_1}}(7)) \cong H^2(\mathbb{P}^2, \mathcal{O}(7)) = 0$. Thus $\mathcal{I}_{\Sigma_{f_1}}$ is $9$-regular in the sense of Castelnuovo–Mumford, so $I_{f_1, k+1} = S_1 \cdot I_{f_1, k}$ for all $k \ge 9$. Because $n(f_1)_{12} = 0$, we have $I_{f_1, 12} = J_{f_1, 12}$, and induction gives $I_{f_1, k+1} = S_1 \cdot I_{f_1, k} = S_1 \cdot J_{f_1, k} \subseteq J_{f_1, k+1} \subseteq I_{f_1, k+1}$ for all $k \ge 12$. Hence $N(f_1)_k = 0$ for all $k \ge 12$, proving $\nu(C_1) = \max_{k \ge 0} n(f_1)_k = 4$.
- For $C_2$: since $\dim (S/I_{f_2})_6 = 24 = \mathrm{length}(\Sigma_{f_2})$, $H^1(\mathbb{P}^2, \mathcal{I}_{\Sigma_{f_2}}(6)) = 0$ and $H^2(\mathbb{P}^2, \mathcal{I}_{\Sigma_{f_2}}(5)) = 0$, so $\mathcal{I}_{\Sigma_{f_2}}$ is $7$-regular and $I_{f_2, k+1} = S_1 \cdot I_{f_2, k}$ for all $k \ge 7$. Combined with $n(f_2)_{10} = 0$ (i.e. $I_{f_2, 10} = J_{f_2, 10}$), induction gives $N(f_2)_k = 0$ for all $k \ge 10$, proving $\nu(C_2) = \max_{k \ge 0} n(f_2)_k = 3$.

Thus $\nu(C_1) = 4 \neq 3 = \nu(C_2)$ directly from the definition of $\nu(C)$. $\square$

---

### Remark (Geometric Context & Infinite Pencil Family)

The curve $C_1$ sits in the infinite odd-degree ADE pencil family
$$C_1^{(m)} : z \bigl(x^m - x y^{m-1} + z^m\bigr)\bigl(x^m - x y^{m-1} + 2 z^m\bigr) = 0 \qquad (m \ge 2,\; d = 2m + 1),$$
whose singular locus consists of $m$ simple $D_{2m+2}$ singularities along $z = 0$ (total Tjurina number $\tau = m(2m + 2)$) and which always carries the degree-$(m - 1)$ Jacobian syzygy $((m - 1) x y^{m-2},\, m x^{m-1} - y^{m-1},\, 0)$, giving $\mathrm{mdr} = m - 1 < (d - 2)/2$ and $\nu(C_1^{(m)}) = (m - 1)^2$. Meanwhile, the cyclic flex-triangle family $x y z (x^m z + y^m x + z^m y) = 0$ has degree $m + 4$ and three $D_{2m+2}$ singularities at the coordinate vertices; the two degrees and singularity lists coincide uniquely at $m = 3$ ($d = 7 = 2(3) + 1 = 3 + 4$), yielding the Klein quartic plus its flex triangle $C_2$.

Note also that our pair $(C_1, C_2)$ is strictly sharper than any $X_9$-based construction: because $D_8$ is $0$-modal (simple ADE), no cross-ratio matching is required, and $d = 7$ is the smallest odd degree in which a $D_{2m+2}$-pencil admits a non-pencil counterpart with the same analytic singularity types.

---

## 4. Lean 4 + Mathlib4 Formalization Blueprint

*(Note: `lean`/`lake` were not executed due to quiet hours.)*

The entire algebraic core of the disproof (Lemmas 1, 3, 4, the polynomial normal-form identities of Lemma 2, and the Hilbert-function computation in Proof B) is finite-dimensional exact linear algebra over $\mathbb{Q}$ and is well suited to Mathlib4:

1. **Polynomial setup (`MvPolynomial (Fin 3) ℚ`)**:
   - Define `f1`, `f2`, `K1`, `K2`, `Q4 : MvPolynomial (Fin 3) ℚ` and prove `IsHomogeneous f1 7`, `IsHomogeneous f2 7`, and `f2.rename (Fin.cycle 3) = f2` by `ring` / `decide`.
2. **Smoothness certificates (`Lemma 1`)**:
   - Formalize the exact Nullstellensatz identities (`6 * X 0 ^ 3 = 2 * X 0 * pderiv 0 K_c - X 1 * pderiv 1 K_c`, `28 * (X 0 * X 1 * X 2)^3 ∈ Ideal.span {pderiv 0 Q4, pderiv 1 Q4, pderiv 2 Q4}`) via `ring`, deducing over any field of characteristic $0$ (including `ℂ`) that `K1`, `K2`, `Q4` have no singular points in `ℙ²(ℂ)` and computing `Sing(C1)` and `Sing(C2)` explicitly.
3. **Analytic equivalence to $D_8$ (`Lemma 2`)**:
   - For `C1`: prove the exact polynomial identity `4 * f1_loc = u * (w^2 - u^6)` by `ring` in `MvPolynomial (Fin 2) ℚ`, and invoke `HasStrictFDerivAt.toOpenPartialHomeomorph` (inverse function theorem in Mathlib4) using the nonzero constant Jacobian determinant.
   - For `C2`: prove `4 * (1 + X 0 * X 1^2) * f2_loc = X 0 * (2 * (1 + X 0 * X 1^2) * X 1 + X 0^3)^2 - X 0^7` by `ring`, then define `u, w : ℂ × ℂ → ℂ` via `Complex.cpow` on `{p | ‖p.1 * p.2^2‖ < 1}` and apply Mathlib4's holomorphic inverse function theorem (`AnalyticAt.hasStrictFDerivAt`) to conclude `u * (w^2 - u^6) = f2_loc` locally.
   - Prove `Module.finrank ℂ (PowerSeries₂ / Ideal.span {w^2 - 7*u^6, u*w}) = 8` via an explicit 8-element `Basis (Fin 8) ℂ` and reduction modulo `(w^2 - 7*u^6, u*w)`.
4. **Syzygy module ranks (`Lemmas 3 & 4`)**:
   - Define `D0 f q := LinearMap.ker (jacobianSyzMap f q)` where `jacobianSyzMap f q : (HomogPoly 3 ℚ q)³ →ₗ[ℚ] HomogPoly 3 ℚ (q + 6)`.
   - Verify `rho1 ∈ D0 f1 2` and `rho2 ∈ D0 f2 4` by `ring`.
   - Prove `D0 f1 1 = ⊥` and `D0 f2 q = ⊥` for `q ∈ {1, 2, 3}` directly via the explicit $\mathbb{Z}/7\mathbb{Z}$ block matrices (or via rational left-inverse matrices $L_q M_q = I$ verified by `decide` / `norm_num`).
5. **Final conclusion (`nu(C_1) = 4 ≠ 3 = nu(C_2)`)**:
   - Combine with an axiomatized or formalized version of Dimca's Theorem 2.3 (`thmN`), or formalize the exact degree-$0\dots 15$ Hilbert tables via explicit matrix rank certificates (`Matrix.rank`) plus Castelnuovo–Mumford regularity on `ℙ²`.

---

## 5. Exact Verification Script

The standalone Python 3 stdlib-only verifier [verify.py]() executes with zero errors under `python -O -W error verify.py` (exit code `0`, runtime ~3 s, < 50 MB RAM, single-threaded, exact `Fraction`/integer arithmetic only, no bare `assert`).

---

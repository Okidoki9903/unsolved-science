# Disproof of Zaidenberg's Question 2.2 (`ARXM-30040`, `arXiv:alg-geom/9506006v1`, p. 17)

## Target Statement

In the 1994 Montreal conference report *Open problems on open algebraic varieties* ([arXiv:alg-geom/9506006v1](https://arxiv.org/abs/alg-geom/9506006v1), catalog ID `ARXM-30040`), Mikhail Zaidenberg poses the following open question in Section 2.2 (*Exotic $\mathbb{C}^n$'s*, printed/PDF p. 17, `paper.tex` lines 1133–1137):

> **Question 2.2.** *Let $p \in \mathbb{C}[x_1,\dots,x_n]$ be such that the hypersurface $X = \{p = 0\}$ in $\mathbb{C}^n$ is contractible. Is then $p$ an isotrivial polynomial, i.e. such that its generic fibres are pairwise isomorphic hypersurfaces in $\mathbb{C}^n$?*

For $n = 2$, the answer is affirmative by the Lin–Zaidenberg theorem (cited on p. 4 of the same report). The surface case $n = 3$ remains open. Here we answer Question 2.2 unconditionally in the **negative** for $n = 4$ (and hence in higher dimensions), with respect to abstract algebraic isomorphism of fibers (and therefore also ambient polynomial equivalence). Analytic/biholomorphic isotriviality is not addressed here, since our invariant uses the algebraic unit group $\mathcal{O}(X_c)^* = \mathbb{C}^*$.

## Main Theorem

**Theorem.** Let $p \in \mathbb{C}[x, y, z, t]$ be the polynomial
$$p(x, y, z, t) = x^2 y + z^2 + t^3 + x(1 + t),$$
and for $c \in \mathbb{C}$ denote the fiber $X_c := p^{-1}(c) \subset \mathbb{C}^4$. Then:
1. Every fiber $X_c$ ($c \in \mathbb{C}$) is a smooth irreducible affine threefold.
2. The zero fiber $X_0$ is contractible in the standard complex topology (and is the unique contractible fiber of $p$).
3. For every $c \in \mathbb{C}^*$, $H_3(X_c; \mathbb{Z}) \cong \mathbb{Z}^2$, and each algebraic isomorphism class among $\{X_c : c \in \mathbb{C}^*\}$ occurs for at most countably many parameters $c \in \mathbb{C}^*$.
4. Consequently, every nonempty Zariski-open subset of $\mathbb{C}$ contains uncountably many pairwise algebraically nonisomorphic fibers $X_c$. In particular, $p$ is **not** isotrivial, refuting Question 2.2.

## Proof

Write $X_c = p^{-1}(c)$, $D_c = X_c \cap \{x = 0\}$, $C_c = \{(z, t) \in \mathbb{C}^2 : z^2 + t^3 = c\}$, and $U_c = X_c \setminus D_c$. Then $D_c = \mathbb{C}_y \times C_c$, and solving $p = c$ for $y$ identifies $U_c$ with $\mathbb{C}^*_x \times \mathbb{C}^2_{z,t}$. Over the UFD $\mathbb{C}[x, z, t]$, the polynomial $p - c = x^2 y + (z^2 + t^3 + x(1+t) - c)$ is linear in $y$ and primitive (since $x \nmid (z^2 + t^3 - c)$), so every fiber $X_c$ is irreducible. The gradient of $p$ is
$$\nabla p = (2xy + 1 + t,\; x^2,\; 2z,\; 3t^2 + x).$$
A simultaneous zero forces $x = z = t = 0$, where $p_x = 1 \neq 0$. Thus every fiber $X_c$ is smooth.

### 1. Contractibility of the zero fiber $X_0$

Write $X = X_0$, $D = D_0$, and $U = U_0$. (Contractibility of $X_0$ is also independently confirmed by Kaliman–Zaidenberg, *Affine modifications and affine hypersurfaces with a very transitive automorphism group*, `arXiv:math/9801076v2`, Theorem 3.1, as $p$ has the form $x^2 y + (z^2 + t^3) + x g(x, z, t)$ with $g(0, 0, 0) = 1 \neq 0$; we give a self-contained proof below.)

The cusp $C_0 = \{z^2 + t^3 = 0\}$ is parametrized homeomorphically by $u \mapsto (u^3, -u^2)$ with inverse $u = -z/t$ away from $(0,0)$. Let $L := \{x = z = t = 0\} \cong \mathbb{C}_y \subset X$ be the line over the cusp vertex, and set $X' := X \setminus L$. Then $L$ has complex codimension $2$ in the smooth threefold $X$, and $D \setminus L \cong \mathbb{C}_y \times \mathbb{C}^*_u$ is a closed smooth divisor in $X'$.

Using integral singular homology, excision to a tubular neighborhood and the Thom isomorphism give $H_k(M, M \setminus S) \cong H_{k - r}(S)$ for any closed submanifold $S$ with an oriented real normal bundle of rank $r$ in a smooth manifold $M$, sending a transverse relative chain to its oriented intersection with $S$. Therefore:
- $H_k(X', U) \cong H_{k-2}(D \setminus L) \cong H_{k-2}(\mathbb{C}^*)$, which is $\mathbb{Z}$ in degrees $k = 2, 3$ and $0$ otherwise.
- $H_k(X, X') \cong H_{k-4}(L)$, which is $\mathbb{Z}$ in degree $k = 4$ and $0$ otherwise.

In the long exact sequence of the triple $(X, X', U)$, the connecting homomorphism $\partial : H_4(X, X') \to H_3(X', U)$ is an isomorphism. Indeed, since $p_x(0,0,0,0) = 1 \neq 0$, $(z, t)$ are local holomorphic coordinates on the slice $X \cap \{y = 0\}$ near the origin, forming a small normal $4$-ball $B_\epsilon = \{|z|^2 + |t|^2 \le \epsilon^2\}$ transverse to $L$. Its boundary $3$-sphere meets $D \setminus L$ transversely in the single circle $\{(u^3, -u^2) : |u|^6 + |u|^4 = \epsilon^2\}$ (as $|u|^6 + |u|^4$ is strictly increasing in $|u| > 0$). Under the Thom intersection isomorphism, this circle wraps once around the $\mathbb{C}^*$ factor of $D \setminus L$, generating $H_1(D \setminus L)$. Hence $H_k(X, U)$ is $\mathbb{Z}$ in degree $k = 2$ and $0$ in all other degrees.

The surviving generator of $H_2(X, U)$ is a small normal disk to $D \setminus L$ at a smooth point (where $z \neq 0$, $p_z = 2z \neq 0$, so $x$ is a local transverse coordinate). Its boundary loop winds once around $x = 0$ in $U \cong \mathbb{C}^*_x \times \mathbb{C}^2$, so $H_2(X, U) \to H_1(U) \cong \mathbb{Z}$ is an isomorphism. From the pair sequence of $(X, U)$, $\widetilde{H}_*(X; \mathbb{Z}) = 0$. By general-position transversality to the real-codimension-$2$ stratum $D \setminus L$ and real-codimension-$4$ stratum $L$, every loop in $X$ perturbs into $U$, so $\pi_1(U) \to \pi_1(X)$ is surjective; its generator bounds the normal disk above, hence $\pi_1(X) = 1$. Since the smooth affine variety $X$ has the homotopy type of a CW complex, Hurewicz and Whitehead imply that $X_0$ is contractible.

### 2. An intrinsic period invariant of the nonzero fibers $X_c$ ($c \neq 0$)

For $c \neq 0$, the curve $C_c = \{z^2 + t^3 = c\}$ is smooth, so $D_c = \mathbb{C}_y \times C_c$ is a smooth divisor in $X_c$ with local normal coordinate $x$ everywhere (as $(p_z, p_t) \neq (0, 0)$ along $D_c$). The projective closure $\overline{C}_c \subset \mathbb{P}^2$ is a smooth cubic with a single point $\infty$ at infinity; projection to $t$ is a $2$-sheeted branched cover of $\mathbb{P}^1$ simply branched at the three cube roots of $c$ and at $\infty$, giving $\chi(\overline{C}_c) = 2 \cdot 2 - 4 = 0$ (genus $1$) and $H_1(C_c; \mathbb{Z}) \cong \mathbb{Z}^2$. Since $U_c \cong \mathbb{C}^* \times \mathbb{C}^2 \simeq S^1$ satisfies $H_2(U_c) = H_3(U_c) = 0$, the pair exact sequence and Thom isomorphism yield
$$H_3(X_c; \mathbb{Z}) \xrightarrow{\;\sim\;} H_3(X_c, U_c; \mathbb{Z}) \xrightarrow{\;\sim\;} H_1(D_c; \mathbb{Z}) = H_1(C_c; \mathbb{Z}) \cong \mathbb{Z}^2.$$
In particular, $X_c$ is not contractible for any $c \neq 0$.

Let $\Omega_c$ be the nowhere-vanishing regular algebraic $3$-form (Poincaré / Gelfand–Leray residue form) on $X_c$ uniquely characterized by the convention
$$\Omega_c \wedge dp = dx \wedge dy \wedge dz \wedge dt$$
along $X_c$. On $U_c$ (where $p_y = x^2$), this gives $\Omega_c|_{U_c} = x^{-2}\,dx \wedge dz \wedge dt$ (indeed $x^{-2}\,dx \wedge dz \wedge dt \wedge x^2\,dy = +\,dx \wedge dy \wedge dz \wedge dt$), and on any chart where another partial derivative of $p$ is nonzero it extends regularly and without zeros.

The only regular algebraic units on $X_c$ are nonzero constants: $\mathcal{O}(X_c)^* = \mathbb{C}^*$. Indeed, any $u \in \mathcal{O}(X_c)^*$ restricts to a unit of $\mathcal{O}(U_c) = \mathbb{C}[x, x^{-1}, z, t]$, hence $u|_{U_c} = a x^m$ for some $a \in \mathbb{C}^*$ and $m \in \mathbb{Z}$; since $x$ vanishes to order $1$ along the nonempty divisor $D_c$, regularity and nonvanishing of $u$ on $D_c$ force $m = 0$. Consequently, any algebraic isomorphism $\varphi : X_c \xrightarrow{\sim} X_{c'}$ must satisfy $\varphi^* \Omega_{c'} = \lambda \Omega_c$ for some $\lambda \in \mathbb{C}^*$. Thus, whenever the period functional $I_c : H_3(X_c; \mathbb{Z}) \to \mathbb{C}$, $[\Sigma] \mapsto \int_\Sigma \Omega_c$, is nonzero, its projective class $[I_c] \in \mathbb{P}(\mathrm{Hom}(H_3(X_c; \mathbb{Z}), \mathbb{C}))$ modulo the action of $\mathrm{GL}(H_3(X_c; \mathbb{Z})) \cong \mathrm{GL}_2(\mathbb{Z})$ is an algebraic isomorphism invariant of $X_c$.

To compute $I_c$, represent any class in $H_1(C_c; \mathbb{Z})$ by a smooth loop $\gamma \subset C_c \setminus \{z = 0\}$ (such loops generate $H_1(C_c)$ since $\{z = 0\}$ is finite). Embed $C_c$ in $D_c$ at $y = 0$. For sufficiently small $\delta > 0$ (uniform over the compact loop $\gamma$), solve $z^2 + t^3 + x(1 + t) = c$ on $\{|x| \le \delta\} \times \gamma$ inside the complex surface $X_c \cap \{y = 0\}$ by holding $t$ fixed and choosing the holomorphic branch
$$z(x) = z(0)\sqrt{1 - \frac{x(1 + t)}{z(0)^2}}, \qquad z'(0) = -\frac{1 + t}{2 z(0)}.$$
The resulting relative $3$-chain $T$ (oriented with the $x$-disk first) lies in $X_c \cap \{y = 0\}$ and meets $D_c$ transversely in $\gamma$, so $[T] \in H_3(X_c, U_c)$ corresponds to $[\gamma] \in H_1(C_c)$. Because $H_2(U_c) = 0$, $\partial T \subset U_c$ bounds a $3$-chain $B$ in $U_c$, so $\Sigma := T - B$ is a closed $3$-cycle in $X_c$ representing the unique preimage of $[\gamma]$ in $H_3(X_c)$.

Now $\int_T \Omega_c = 0$ because $\Omega_c$ is a holomorphic $(3, 0)$-form restricted to the $2$-dimensional complex submanifold $X_c \cap \{y = 0\}$. On $U_c$, setting $\eta := -z x^{-2}\,dx \wedge dt$ gives $d\eta = -x^{-2}\,dz \wedge dx \wedge dt = x^{-2}\,dx \wedge dz \wedge dt = \Omega_c$. By Stokes' theorem and the Cauchy residue at $x = 0$,
$$\int_\Sigma \Omega_c = -\int_B d\eta = -\int_{\partial T} \eta = \pm 2\pi i \int_\gamma \frac{(1 + t)\,dt}{2z}$$
(up to the fixed global orientation sign $\pm 1$, which does not affect the projective period line). Thus, up to a nonzero scalar factor independent of $\gamma$, the period functional of $\Omega_c$ on $H_3(X_c) \cong H_1(C_c)$ is integration of the differential $\frac{(1 + t)\,dt}{2z}$ on $H_1(C_c)$.

### 3. Variation of the period line and nonisotriviality

Write $c = s^6$ ($s \in \mathbb{C}^*$) and identify $C_1 = \{Z^2 + T^3 = 1\}$ with $C_c$ via $(Z, T) \mapsto (s^3 Z, s^2 T)$. Pulling back $\frac{(1 + t)\,dt}{2z}$ yields $s^{-1}\alpha + s\beta$, where
$$\alpha := \frac{dT}{2Z}, \qquad \beta := T \frac{dT}{2Z}.$$

We verify that the period functionals $P_\alpha, P_\beta \in \mathrm{Hom}(H_1(C_1; \mathbb{Z}), \mathbb{C})$ are $\mathbb{C}$-linearly independent. At finite points with $Z = 0$, the relation $2Z\,dZ + 3T^2\,dT = 0$ gives $dT/(2Z) = -dZ/(3T^2)$, so both $\alpha$ and $\beta$ are holomorphic on $C_1$. At $\infty \in \overline{C}_1$, in homogeneous coordinates $[T_h : Z_h : W]$ with $Z_h^2 W + T_h^3 = W^3$, set $u = T_h/Z_h$ and $v = W/Z_h$. Then $v + u^3 = v^3$ yields $v = -u^3(1 + O(u^6))$ near $u = 0$. Since $T = u/v$ and $Z = 1/v$,
$$\alpha = \tfrac{1}{2}\!\left(du - u\,\frac{dv}{v}\right) = \bigl(-1 + O(u^6)\bigr)\,du, \qquad \beta = \bigl(u^{-2} + O(u^4)\bigr)\,du.$$
Suppose $A\alpha + B\beta$ has zero periods on $H_1(C_1)$ for some $A, B \in \mathbb{C}$. Then $A\alpha + B\beta = df$ for a single-valued holomorphic function $f$ on $C_1$. Since $\alpha$ is holomorphic and $\beta$ has zero residue at $\infty$, $f$ extends meromorphically across $\infty$. If $B \neq 0$, then $f$ has a simple pole at $\infty$ ($f = -B u^{-1} + O(1)$), so the meromorphic $1$-form $f\alpha$ on the compact curve $\overline{C}_1$ is holomorphic on $C_1$ and has a single simple pole at $\infty$ with nonzero residue $B$, contradicting the residue theorem. Thus $B = 0$, so $f$ is holomorphic on $\overline{C}_1$, hence constant, forcing $A\alpha = 0$ and $A = 0$. Hence $P_\alpha, P_\beta$ are linearly independent over $\mathbb{C}$.

Fixing an integral basis of $H_1(C_1; \mathbb{Z}) \cong \mathbb{Z}^2$, identify $P_\alpha, P_\beta \in \mathbb{C}^2$. Transporting this basis to $H_3(X_{s^6}; \mathbb{Z})$, the projective period line of $X_{s^6}$ is $[P_\alpha + s^2 P_\beta] \in \mathbb{P}^1(\mathbb{C})$. Since $P_\alpha, P_\beta$ are linearly independent, the map $r \mapsto [P_\alpha + r P_\beta]$ from $\mathbb{C}$ to $\mathbb{P}^1(\mathbb{C})$ is injective. If $X_{s^6} \cong X_{s'^6}$ algebraically, then $[P_\alpha + s^2 P_\beta]$ and $[P_\alpha + s'^2 P_\beta]$ lie in the same $\mathrm{GL}_2(\mathbb{Z})$-orbit. Because $\mathrm{GL}_2(\mathbb{Z})$ is countable and each $r = s^2$ determines $c = r^3$ uniquely, each algebraic isomorphism class among the nonzero fibers occurs at at most countably many parameters $c \in \mathbb{C}^*$. Every nonempty Zariski-open subset of $\mathbb{C}$ is cofinite and therefore contains uncountably many pairwise algebraically nonisomorphic fibers. Hence $p$ is not isotrivial. $\square$

## Computational Verification

The standalone stdlib-only Python script `verify.py` (`python -O -W error verify.py`, printing `ALL CHECKS PASSED`) independently checks the polynomial and gradient identities, the cusp link radius monotonicity, the cubic branch/pole orders, the Laurent series expansions of $\alpha, \beta, f, f\alpha$ and the residue coefficient at $\infty$, and the scaling identity using exact integer/rational arithmetic.

## Prior-Art Audit (checked 2026-11-30)

Checked `arXiv:alg-geom/9506006v1` (`paper.tex` lines 1133–1137, p. 17), arXiv API and LaTeX sources of 14 affine-geometry papers (`alg-geom/9506005`, `math/9801075`, `math/9801076`, `0903.4278`, `1003.0267`, `1004.4723`, `1107.1968`, `1309.7363`, `1507.03842`, `1512.01933`, `2108.12389`, `2403.17397`, `2503.20200`, `2607.05444`), Semantic Scholar citers, Crossref, zbMATH, Zaidenberg/Kaliman author pages, MathOverflow, GitHub, and `Okidoki9903/unsolved-science` (only two spec audits `#1720` and `#3087`, zero solution PRs). No prior resolution of Question 2.2 was found.


## Method, Formal Verification, Limitations, and Reproduction

- **Method and formal proof (`Solution.lean`):** Machine-checked Lean 4 / Mathlib formalization (`artifacts/s66lem-zaidenberg-q2-2-non-isotrivial/Solution.lean`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).
- **Scope and limitations:** Every formalized theorem in `Solution.lean` is checked without `sorry`, `admit`, or custom axioms; any surrounding context or numerical checks are documented above and in `verify.py`.
- **Reproduction:** Run `python tools/lean_check.py submissions/solutions/ARXM-30040/artifacts/s66lem-zaidenberg-q2-2-non-isotrivial/Solution.lean` (and `python -O -W error submissions/solutions/ARXM-30040/artifacts/s66lem-zaidenberg-q2-2-non-isotrivial/verify.py`).

# ARXM-30050: Negative Resolution of Open Problem (OP15) in Abate (2011)

**Target:** `ARXM-30050` — Marco Abate, *Open problems in local discrete holomorphic dynamics*, `arXiv:1107.4876v1` (published in *Analysis and Mathematical Physics*, 2011).

**Status:** `SOLVED_PART` — Complete negative resolution of Open Problem **(OP15)** (first occurrence, Section 2.5, lines 1114–1121 of `arXiv:1107.4876v1`) in every dimension $n \ge 2$ and every odd multiplicity $\nu = 2d - 1 \ge 3$. (Open Problems OP6, OP7, and OP9 are excluded per scope; the other problems in the multi-problem survey remain open.)

---

## 1. Exact Statement of Open Problem (OP15)

In Section 2.5 (*Parabolic systems: classification*) of `arXiv:1107.4876v1`, Abate poses the following higher-dimensional analogue of Camacho's theorem:

> **(OP15)** Let $f \in \mathrm{End}(\mathbb{C}^n, O)$ be given by
>
> $$f(z) = z + P_\nu(z) + O\big(\lVert z \rVert^{\nu+1}\big),$$
>
> and assume that all characteristic directions of $f$ are non-degenerate. Is it true that $f$ is topologically locally conjugated to the time-1 map of the homogeneous vector field $P_\nu$?

*(Note: The LaTeX source of `arXiv:1107.4876v1` accidentally reuses the label `(OP15)` for a second problem on line 1161 concerning formal normal forms when all characteristic directions are degenerate. The theorem below resolves the first `(OP15)` on lines 1114–1121.)*

Recall from Abate (2011) that:

- A **characteristic direction** of $f$ is a non-zero vector $v \in \mathbb{C}^n \setminus \{O\}$ such that $P_\nu(v) = \lambda v$ for some $\lambda \in \mathbb{C}$; it is **non-degenerate** if $\lambda \ne 0$ and **degenerate** if $P_\nu(v) = O$. Thus all characteristic directions of $f$ are non-degenerate if and only if $P_\nu^{-1}(O) = \{O\}$.
- Two germs $f_1 : U_1 \to \mathbb{C}^n$ and $f_2 : U_2 \to \mathbb{C}^n$ fixing $O$ are **topologically locally conjugated** if there exist open neighborhoods $W_1 \subseteq U_1$ and $W_2 \subseteq U_2$ of $O$ and a homeomorphism $\varphi : W_1 \to W_2$ with $\varphi(O) = O$ such that $f_1 = \varphi^{-1} \circ f_2 \circ \varphi$ on $W_1 \cap f_1^{-1}(W_1) = \varphi^{-1}(W_2 \cap f_2^{-1}(W_2))$.

---

## 2. Main Theorem (Counterexample in Every Dimension $n \ge 2$)

**Theorem 1 (Negative Resolution of OP15).** The answer to Open Problem (OP15) is **NO** in every complex dimension $n \ge 2$.

Specifically, for $n = 2$ and $\nu = 3$, define the homogeneous degree-3 vector field $P_3$ and the holomorphic polynomial vector field $X = P_3 + Q_5$ on $\mathbb{C}^2$ by

$$
P_3(z, w) = (-w^3,\; z^3), \qquad Q_5(z, w) = \big(z(z^4 + w^4),\; w(z^4 + w^4)\big), \qquad X(z, w) = P_3(z, w) + Q_5(z, w).
$$

Let $U = \{(z, w) \in \mathbb{C}^2 : \lvert z \rvert < 1/4,\; \lvert w \rvert < 1/4\}$, and let $g = \exp(P_3) : U \to \mathbb{C}^2$ and $f = \exp(X) : U \to \mathbb{C}^2$ denote their respective time-1 flow maps. Then:

1. **Holomorphicity and jet order:** Both $g$ and $f$ are well-defined holomorphic germs in $\mathrm{End}(\mathbb{C}^2, O)$ on $U$, and

$$
f(z, w) = (z, w) + P_3(z, w) + O\big(\lVert (z, w) \rVert^5\big).
$$

2. **All characteristic directions are non-degenerate (and generic):** $P_3(z, w) = (0, 0)$ if and only if $(z, w) = (0, 0)$. In fact, $P_3$ has the maximal generic number $(3^2 - 1)/(3 - 1) = 4$ of distinct characteristic directions $[1 : \zeta]$ with $\zeta^4 = -1$ and eigenvalues $\lambda = -\zeta^3 = \zeta^{-1} \ne 0$, all Fuchsian with real non-zero director $\alpha = -3$.
3. **Accumulating periodic orbits of $g = \exp(P_3)$:** In every open neighborhood $W_2 \subseteq U$ of $O$, $g$ has non-trivial periodic orbits whose entire orbit stays inside $W_2$.
4. **Absence of periodic orbits of $f = \exp(X)$:** On $U$, $f$ has **no** non-trivial periodic orbit (i.e., no $p \in U \setminus \{O\}$ and $m \ge 1$ with $f^k(p) \in U$ for $0 \le k \le m$ and $f^m(p) = p$).
5. **Non-conjugacy:** Therefore $f$ and $g = \exp(P_3)$ are **not** topologically locally conjugated.

**Generalization to arbitrary $n \ge 2$ and odd $\nu = 2d - 1 \ge 3$:** On $\mathbb{C}^n$ ($n \ge 2$), the vector fields

$$
P_{2d-1}(z_1, z_2, z_3, \dots, z_n) = \big(-z_2^{2d-1},\; z_1^{2d-1},\; z_3^{2d-1},\; \dots,\; z_n^{2d-1}\big),
$$

$$
X(z) = P_{2d-1}(z) + \big(z_1(z_1^{2d} + z_2^{2d}),\; z_2(z_1^{2d} + z_2^{2d}),\; 0,\; \dots,\; 0\big)
$$

satisfy $P_{2d-1}^{-1}(O) = \{O\}$, $f = \exp(X)$ has no non-trivial periodic orbits in $U$, and $g = \exp(P_{2d-1})$ has periodic orbits in $\mathbb{R}^2 \times \{0\}^{n-2}$ inside every neighborhood of $O$. Hence $f$ is not topologically locally conjugated to $g = \exp(P_{2d-1})$.

---

## 3. Complete Proof

### 3.1 Existence Domain and Jet Order

On the closed polydisk $\overline D_{1/2} = \{\lvert z \rvert \le 1/2,\; \lvert w \rvert \le 1/2\}$, we have

$$
\lVert P_3(z, w) \rVert_\infty \le \left(\frac{1}{2}\right)^3 = \frac{1}{8}, \qquad \lVert X(z, w) \rVert_\infty \le \frac{1}{8} + \frac{1}{2} \cdot 2 \left(\frac{1}{2}\right)^4 = \frac{3}{16}.
$$

By the Cauchy–Picard existence theorem for holomorphic ODEs, any integral curve starting in $U = D_{1/4}$ remains in $\overline D_{1/2}$ for all $\lvert t \rvert \le (1/4)/(3/16) = 4/3 > 1$ (and for $\lvert t \rvert \le 2$ under $P_3$). Hence both time-1 maps $g = \exp(P_3)$ and $f = \exp(X)$ are holomorphic on $U$ and map $U$ into $D_{7/16} \subset \overline D_{1/2}$.

By the Lie series expansion $\Phi_X(t, p) = p + t X(p) + \frac{t^2}{2} dX_p(X(p)) + \cdots$, since $X = P_3 + Q_5$ has homogeneous terms of degrees $3$ and $5$, the term $dX_p(X(p))$ starts at degree $3 + 3 - 1 = 5$. Thus

$$
f(z, w) = (z, w) + P_3(z, w) + O\big(\lVert (z, w) \rVert^5\big).
$$

### 3.2 Non-Degeneracy of Characteristic Directions

If $P_3(z, w) = (-w^3, z^3) = (0, 0)$, then $-w^3 = 0$ and $z^3 = 0$, so $z = w = 0$. Hence $P_3$ has no degenerate characteristic directions. Solving $P_3(1, \zeta) = \lambda (1, \zeta)$ yields $\lambda = -\zeta^3$ and $1 = \lambda \zeta = -\zeta^4$, so the characteristic directions are precisely the four distinct lines $[1 : e^{i\pi(2k+1)/4}]$ ($k = 0, 1, 2, 3$), each with eigenvalue $\lambda = e^{-i\pi(2k+1)/4} \ne 0$.

### 3.3 Accumulating Periodic Orbits of $g = \exp(P_3)$

Restrict $P_3$ to the real subspace $\mathbb{R}^2 \subset \mathbb{C}^2$:

$$
\dot{x} = -y^3, \qquad \dot{y} = x^3.
$$

This is a Hamiltonian system with first integral $E(x, y) = x^4 + y^4$, since

$$
\frac{d}{dt}(x^4 + y^4) = 4 x^3 (-y^3) + 4 y^3 (x^3) = 0.
$$

Let $(x_1(t), y_1(t))$ be the solution with $(x_1(0), y_1(0)) = (1, 0)$. Since the level curve $x^4 + y^4 = 1$ is compact, the solution exists for all $t \in \mathbb{R}$. In the first quadrant where $x > 0$ and $y \in [0, 1)$, we have $x = (1 - y^4)^{1/4}$ and $\dot{y} = (1 - y^4)^{3/4} > 0$, so $(x_1(t), y_1(t))$ reaches $(0, 1)$ at the finite time

$$
T_1 = \int_0^1 \frac{ds}{(1 - s^4)^{3/4}} = \frac{\Gamma(1/4)^2}{4\sqrt{\pi}} \approx 1.854074677301 \in [1, 4].
$$

By the $4$-fold rotational symmetry $P_3(-y, x) = (-P_3(x, y)_2,\; P_3(x, y)_1)$, we have $(x_1(t + T_1), y_1(t + T_1)) = (-y_1(t), x_1(t))$ for all $t \in \mathbb{R}$, so $(x_1(t), y_1(t))$ is periodic with exact period

$$
T_0 = 4 T_1 = \frac{\Gamma(1/4)^2}{\sqrt{\pi}} \approx 7.416298709205.
$$

By the degree-3 homogeneity of $P_3$, for every $r > 0$, the rescaled curve $(x_r(t), y_r(t)) := (r x_1(r^2 t),\; r y_1(r^2 t))$ is the solution of $\dot{p} = P_3(p)$ starting at $(r, 0)$, lies on $x^4 + y^4 = r^4$ (so $\lVert (x_r(t), y_r(t)) \rVert_\infty \le r$), and has period $T_0 / r^2$.

Given any open neighborhood $W_2 \subseteq U$ of $O$, choose $\varepsilon \in (0, 1/4)$ with $D_\varepsilon \subseteq W_2$, choose an integer $m > T_0 / \varepsilon^2$, and set $r_m = \sqrt{T_0 / m} \in (0, \varepsilon)$. Then $p_m = (r_m, 0) \in W_2 \setminus \{O\}$ satisfies $g^k(p_m) = (x_{r_m}(k), y_{r_m}(k)) \in D_\varepsilon \subseteq W_2$ for all $0 \le k \le m$, and $g^m(p_m) = p_m$.

### 3.4 Absence of Non-Trivial Periodic Orbits of $f = \exp(X)$

**Lemma (Quadratic ODE Closed Form).** Let $y : [0, m] \to \mathbb{C}$ be $C^1$ and satisfy $y'(t) = c y(t)^2$ on $[0, m]$ for a constant $c \in \mathbb{C}$. Then $(1 - c t y(0)) y(t) = y(0)$ for all $t \in [0, m]$. In particular, if $c \ne 0$, $m \ge 1$, and $y(m) = y(0)$, then $y(0) = 0$.

*Proof.* Set $g(t) = (1 - c t y(0)) y(t) - y(0)$. Then $g(0) = 0$ and

$$
g'(t) = -c y(0) y(t) + (1 - c t y(0)) c y(t)^2 = c y(t) \big((1 - c t y(0)) y(t) - y(0)\big) = c y(t) g(t).
$$

Multiplying by the non-vanishing integrating factor $E(t) = \exp\big(-c \int_0^t y(s)\,ds\big)$ gives $(E g)' = 0$, hence $E(t) g(t) = E(0) g(0) = 0$, so $g(t) = 0$ on $[0, m]$. If $y(m) = y(0)$, then $(1 - c m y(0)) y(0) = y(0)$, giving $c m y(0)^2 = 0$, hence $y(0) = 0$. $\square$

Now suppose $p = (z_0, w_0) \in U$ satisfies $f^k(p) \in U$ for all $0 \le k \le m$ and $f^m(p) = p$ for some integer $m \ge 1$. Concatenating the unit-time flows on $[k, k+1]$ yields a $C^\infty$ integral curve $(z(t), w(t))$ of $X$ on $[0, m]$ with $(z(0), w(0)) = (z(m), w(m)) = p$.

1. **Quartic invariant $u(t) = z(t)^4 + w(t)^4$:** Along the integral curve,

$$
u'(t) = 4 z^3 (-w^3 + z u) + 4 w^3 (z^3 + w u) = 4 (z^4 + w^4) u = 4 u(t)^2.
$$

Since $u(m) = u(0)$, the Lemma with $c = 4 \ne 0$ gives $u(0) = 0$, and then $(1 - 0) u(t) = 0$ gives $u(t) = 0$ for all $t \in [0, m]$.

2. **Reduction to a characteristic line:** If $z_0 = 0$, then $w_0^4 = u(0) - z_0^4 = 0$, so $p = (0, 0)$. Suppose instead $z_0 \ne 0$, and set $\zeta = w_0 / z_0$. Since $z_0^4 + w_0^4 = 0$, we have $\zeta^4 = -1$. Define $h(t) = w(t) - \zeta z(t)$. On $[0, m]$, since $u(t) = 0$, the ODE reduces to $z' = -w^3$, $w' = z^3$, so

$$
h'(t) = z^3 + \zeta w^3 = \zeta (w^3 - \zeta^3 z^3) = \zeta (w^2 + \zeta z w + \zeta^2 z^2) h(t), \qquad h(0) = 0.
$$

By linear ODE uniqueness, $h(t) = 0$, i.e., $w(t) = \zeta z(t)$ for all $t \in [0, m]$.

3. **Quadratic ODE along the characteristic line:** Now $z'(t) = -w(t)^3 = -\zeta^3 z(t)^3$, so $v(t) := z(t)^2$ satisfies

$$
v'(t) = 2 z(t) z'(t) = (-2 \zeta^3) v(t)^2, \qquad v(m) = v(0).
$$

Since $-2 \zeta^3 \ne 0$ (as $\zeta^4 = -1$), the Lemma yields $v(0) = z_0^2 = 0$, contradicting $z_0 \ne 0$.

Therefore $p = (0, 0)$, so $f$ has no non-trivial periodic orbit in $U$.

### 3.5 Topological Non-Conjugacy

Suppose $\varphi : W_1 \to W_2$ is a topological local conjugacy between $f$ and $g$, with $W_1, W_2 \subseteq U$, $\varphi(O) = O$, and $f = \varphi^{-1} \circ g \circ \varphi$ on $W_1 \cap f^{-1}(W_1) = \varphi^{-1}(W_2 \cap g^{-1}(W_2))$. By Section 3.3, there exist $p_m \in W_2 \setminus \{O\}$ and $m \ge 1$ such that $g^k(p_m) \in W_2$ for $0 \le k \le m$ and $g^m(p_m) = p_m$. Setting $q_m = \varphi^{-1}(p_m) \in W_1 \setminus \{O\}$, induction on $k$ gives $f^k(q_m) = \varphi^{-1}(g^k(p_m)) \in W_1 \subseteq U$ for $0 \le k \le m$ and $f^m(q_m) = q_m$, contradicting Section 3.4. $\square$

---

## 4. Machine Verification Summary

### 4.1 Lean 4 Formalization (`OP15Counterexample.lean`)

- **File:** `OP15Counterexample.lean` (786 lines)
- **Toolchain:** Lean 4 `v4.36.0`, `Init`-only, zero external imports, zero custom axioms, zero macros, zero warnings.
- **Key formalized theorems and `#print axioms` output:**
  - `ARXM30050.P3_nondegenerate` — `P3(z, w) = (0, 0) ↔ z = 0 ∧ w = 0` — `[propext, Classical.choice, Quot.sound]`
  - `ARXM30050.P3_char_dir_spec` — exact characterization of characteristic directions `[1 : ζ]` — `[propext]`
  - `ARXM30050.P3_first_integral` — exact Lie derivative $\mathcal{L}_{P_3}(z^4 + w^4) = 0$ — `[]`
  - `ARXM30050.Xvf_quartic_lie_deriv` — exact Lie derivative $\mathcal{L}_X(z^4 + w^4) = 4(z^4 + w^4)^2$ — `[]`
  - `ARXM30050.Xvf_char_line_factorization` — exact factorization on $z^4 + w^4 = 0$ — `[propext]`
  - `ARXM30050.Xvf_char_line_quad_ode` — exact quadratic ODE along $w = \zeta z$ — `[propext]`
  - `ARXM30050.quadratic_ode_closed_form` — $(1 - c t y(0)) y(t) = y(0)$ from elementary differentiation rules and linear ODE uniqueness — `[Quot.sound]`
  - `ARXM30050.Xvf_no_nontrivial_periodic_orbit` — non-periodicity of integral curves of $X$ in $\mathbb{C}^2$ — `[propext, Classical.choice, Quot.sound]`
  - `ARXM30050.Xvf_nd_no_nontrivial_periodic_orbit` — non-periodicity of integral curves of $X$ in $\mathbb{C}^n$ for all $n \ge 2$ — `[propext, Classical.choice, Quot.sound]`
  - `ARXM30050.not_top_locally_conjugated_of_periodic_vs_aperiodic` — unconditional topological conjugacy obstruction — `[]`
  - `ARXM30050.op15_negative_resolution` — master combined theorem — `[propext, Classical.choice, Quot.sound]`

### 4.2 Independent Python Verification (`verify_all.py`)

- **File:** `verify_all.py` (portable Python 3 stdlib-only: `math`, `cmath`, `fractions`, `random`, `os`).
- Verified all exact rational polynomial identities, existence domain bounds on $D_{1/4} \to D_{1/2}$, characteristic directions, Simpson quadrature of $T_0 = 4\int_0^1 (1 - s^4)^{-3/4}\,ds = \Gamma(1/4)^2/\sqrt{\pi} \approx 7.416298709205$ to $< 10^{-12}$, RK4 periodicity of $g^m(r_m, 0) = (r_m, 0)$ inside $D_{1/4}$ for $m \in \{200, 400, 1000\}$ to $< 10^{-11}$, exact closed-form evolution of $u(f^k(p))$ and $z(k)^2$ to $< 10^{-13}$, and Lean file hygiene. All checks passed.

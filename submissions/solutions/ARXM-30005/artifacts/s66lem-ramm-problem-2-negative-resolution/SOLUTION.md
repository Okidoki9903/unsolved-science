# [ARXM-30005] Solution: Unconditional Negative Resolution of A. G. Ramm's Problem 2

## 1. Exact Verbatim Problem Statement

**Source:** A. G. Ramm, *Three open problems in analysis*, `arXiv:math/0603631v1` (2006), Section 1, Problem 2 (lines 135–155 of `math/0603631` TeX source); `unsolvedscience.org` catalog ID `ARXM-30005`.

> **2. A uniqueness problem.**
>
> Let $L$ and $M$ be elliptic, second order, selfadjoint, strictly positive Dirichlet operators in a bounded domain $D$ in $\mathbb{R}^n$, $n > 1$, with a smooth connected boundary $S$, and the coefficients of $L$ and $M$ are real-valued functions, so that all the functions below are real-valued. Let $a(x)$ and $b(x)$ be strictly positive functions, smooth in the closure of $D$. Let
> $$Lu + a(x)v = 0 \text{ in } D, \quad -b(x)u + Mv = 0 \text{ in } D, \quad u = v = 0 \text{ on } S. \qquad (*)$$
> **Problem 2:** *Does $(*)$ imply*
> $$u = v = 0 \text{ in } D? \qquad (**)$$
> It is of no interest to give sufficient conditions for $(**)$ to hold, such as, e.g., $|b - a|$ is small, or $L = M$, or some other conditions. What is of interest is to answer the question as stated, without any additional assumptions, by either proving $(**)$ or constructing a counterexample.
>
> In the one-dimensional case the answer to the question $(**)$ is yes (see [LG]).

**Recent reaffirmation of openness by the author:** In A. G. Ramm, *A Uniqueness Result for a Coupled System of Elliptic PDEs*, *Annals of Mathematics and Physics* **8**(2) (2025), 071–072, Ramm proved uniqueness only for *constant* positive couplings $a, b > 0$ (as a partial contribution to Problem 2) and explicitly re-posed the variable-coefficient question as open.

---

## 2. Main Theorem

**Theorem (Negative Answer to Ramm's Problem 2 in Every Dimension $n \ge 2$).**
*For every integer $n \ge 2$, let $D = B_1(0) = \{x \in \mathbb{R}^n : |x| < 1\}$ be the open unit ball in $\mathbb{R}^n$ (whose boundary $S = \mathbb{S}^{n-1}$ is smooth and connected), and let $L, M$ be the constant-coefficient, real-valued, second-order, self-adjoint, strictly positive elliptic Dirichlet operators on $D$ defined by*
$$L u := -\partial_{x_1}^2 u - 3 \partial_{x_2}^2 u - 2 \sum_{j=3}^n \partial_{x_j}^2 u, \qquad M v := -3 \partial_{x_1}^2 v - \partial_{x_2}^2 v - 2 \sum_{j=3}^n \partial_{x_j}^2 v,$$
*with domain $\mathcal{D}(L) = \mathcal{D}(M) = H^2(D) \cap H_0^1(D)$. Then there exist smooth, strictly positive, real-valued functions $a, b \in C^\infty(\overline{D})$ (with $a(x) > 0$ and $b(x) > 0$ for all $x \in \overline{D}$) and nontrivial real-valued functions $u, v \in C^\infty(\overline{D}) \setminus \{0\}$ such that*
$$L u + a(x) v = 0 \text{ in } D, \qquad -b(x) u + M v = 0 \text{ in } D, \qquad u = v = 0 \text{ on } S.$$
*Hence the answer to Problem 2 is **No** in every dimension $n \ge 2$.*

---

## 3. Complete Rigorous Proof

Fix any integer $n \ge 2$ and set $D := B_1(0) \subset \mathbb{R}^n$, $S := \partial D = \mathbb{S}^{n-1}$. Write points of $\mathbb{R}^n$ as $x = (x_1, x_2, x')$ with $x' = (x_3, \dots, x_n) \in \mathbb{R}^{n-2}$ (omitted when $n = 2$).

### Step 1 (Symmetry reduction via $90^\circ$ rotation)

Define the orthogonal transformation $R : \mathbb{R}^n \to \mathbb{R}^n$ by
$$R(x_1, x_2, x') := (-x_2, x_1, x').$$
Then $R(D) = D$, $R^{-1}(x_1, x_2, x') = (x_2, -x_1, x')$, and $R^2(x_1, x_2, x') = (-x_1, -x_2, x') = R^{-2}(x_1, x_2, x')$. Define the unitary operators $(U_R w)(x) := w(R x)$, $(U_{R^{-1}} w)(x) := w(R^{-1} x)$, and $(U_{R^2} w)(x) := w(R^2 x)$ on $L^2(D)$.

**Lemma 1.** *Both $L$ and $M$ are second-order, self-adjoint, strictly positive elliptic Dirichlet operators on $L^2(D)$ with domain $H^2(D) \cap H_0^1(D)$ and compact self-adjoint inverses $L^{-1}, M^{-1} : L^2(D) \to L^2(D)$. Moreover:*
1. $U_{R^{-1}} L U_R = M$ and $U_{R^2} L U_{R^2} = L$.
2. Let $\mathcal{H}_{\mathrm{odd}} := \{u \in L^2(D) : U_{R^2} u = -u\}$ (real-valued). Suppose $a \in C^\infty(\overline{D})$ satisfies $a > 0$ on $\overline{D}$ and $a \circ R^2 = a$, and suppose $u \in \mathcal{H}_{\mathrm{odd}} \cap C^\infty(\overline{D}) \setminus \{0\}$ vanishes on $S$ and satisfies
$$L u + a (U_{R^{-1}} u) = 0 \quad \text{in } D.$$
Setting $v := U_{R^{-1}} u \in C^\infty(\overline{D}) \setminus \{0\}$ and $b := U_{R^{-1}} a \in C^\infty(\overline{D})$ (so $b > 0$ on $\overline{D}$), the pair $(u, v)$ satisfies $(*)$.

*Proof.* Write $L u = -\nabla \cdot (A \nabla u)$ and $M v = -\nabla \cdot (B \nabla v)$, where $A = \mathrm{diag}(1, 3, 2, \dots, 2)$ and $B = \mathrm{diag}(3, 1, 2, \dots, 2)$. Both matrices are constant, real, symmetric, and satisfy $A, B \succeq I_n$. By the Lax–Milgram theorem, the Friedrichs extension, Poincaré's inequality on $B_1(0)$, and global $H^2$-elliptic regularity on the smooth domain $B_1(0)$ (Evans, *Partial Differential Equations*, §6.3, Theorem 4), $L$ and $M$ are self-adjoint on $L^2(D)$ with domain $H^2(D) \cap H_0^1(D)$, satisfy $\langle L u, u \rangle \ge \|\nabla u\|_{L^2}^2 \ge \lambda_1(B_1(0)) \|u\|_{L^2}^2$, and have compact self-adjoint inverses $L^{-1}, M^{-1} : L^2(D) \to H^2(D) \cap H_0^1(D) \hookrightarrow L^2(D)$ by the Rellich–Kondrachov theorem.

For (1), direct computation gives $R A R^T = B$ and $R^2 A (R^2)^T = A$. Hence for $w \in H^2(D) \cap H_0^1(D)$,
$$(L(w \circ R))(x) = -\mathrm{tr}\!\big(R A R^T (\nabla^2 w)(R x)\big) = (M w)(R x),$$
so $U_{R^{-1}} L U_R = M$, and identically $U_{R^2} L U_{R^2} = L$.

For (2), $v = u \circ R^{-1}$ vanishes on $S$ since $R^{-1}(S) = S$, and $v \circ R = u$. Using (1), $L u = -a v$, and $U_{R^2} u = -u$:
$$(M v)(x) = (U_{R^{-1}} L U_R v)(x) = (L u)(R^{-1} x) = -a(R^{-1} x) v(R^{-1} x) = -b(x) u(R^{-2} x) = -b(x) (-u(x)) = b(x) u(x),$$
giving $-b(x) u + M v = 0$ in $D$. $\square$

---

### Step 2 (Exact Green's function sign lemma for every $n \ge 2$)

Let $G_L(x, y)$ denote the Dirichlet Green's function of $L$ on $D = B_1(0)$, so that $(L^{-1} f)(x) = \int_D G_L(x, y) f(y)\, dy$ for $f \in L^2(D)$. Because $U_{R^2} L U_{R^2} = L$ and $R^2$ is an orthogonal involution of $D$, $G_L(R^2 x, R^2 y) = G_L(x, y)$, hence $G_L(R^2 x, y) = G_L(x, R^2 y)$.

Set $t := \frac{1}{15}$ and define the interior point
$$p_1 := (t, -t, 0') = \left(\frac{1}{15}, -\frac{1}{15}, 0, \dots, 0\right) \in B_1(0).$$
Then $R^2 p_1 = (-t, t, 0') = -p_1$ and $R^{-1} p_1 = (-t, -t, 0')$. Note that $p_1$, $R^2 p_1$, and $R^{-1} p_1$ are pairwise distinct points in $B_1(0)$.

**Lemma 2.** *For every $n \ge 2$,*
$$K_{12}(p_1, p_1) := G_L(R^{-1} p_1, p_1) - G_L(R^{-1} p_1, R^2 p_1) < 0.$$

*Proof.* Define the linear isomorphism $J : \mathbb{R}^n \to \mathbb{R}^n$ by
$$J(x_1, x_2, x') := \left(x_1, \; \frac{x_2}{\sqrt{3}}, \; \frac{x'}{\sqrt{2}}\right).$$
Then $J A J^T = I_n$ and $|\det J| = 3^{-1/2} 2^{-(n-2)/2} > 0$. Setting $\tilde{u}(\tilde{x}) := u(J^{-1} \tilde{x})$, we have $(L u)(x) = (-\Delta \tilde{u})(J x)$ on the image ellipsoid
$$E := J(B_1(0)) = \left\{(y_1, y_2, y') \in \mathbb{R}^n : y_1^2 + 3 y_2^2 + 2 |y'|^2 < 1\right\}.$$
Therefore, by the change of variables $\tilde{y} = J y$,
$$G_L(x, y) = |\det J|\, G_{-\Delta, E}(J x, J y),$$
where $G_{-\Delta, E}$ is the Dirichlet Green's function of $-\Delta$ on $E$. Decompose
$$G_{-\Delta, E}(\tilde{x}, \tilde{y}) = \Phi_n(|\tilde{x} - \tilde{y}|) - H_E(\tilde{x}, \tilde{y}),$$
where $\Phi_n(r)$ is the radially symmetric fundamental solution of $-\Delta$ on $\mathbb{R}^n$,
$$\Phi_2(r) = -\frac{1}{2\pi} \log r, \qquad \Phi_n(r) = c_n r^{2-n} \quad \left(n \ge 3,\; c_n = \frac{1}{(n-2)\omega_{n-1}} > 0\right),$$
and for each fixed $\tilde{x} \in E$, $\tilde{y} \mapsto H_E(\tilde{x}, \tilde{y})$ is the unique function in $C^\infty(E) \cap C(\overline{E})$ satisfying $\Delta_{\tilde{y}} H_E(\tilde{x}, \tilde{y}) = 0$ in $E$ and $H_E(\tilde{x}, \tilde{y}) = \Phi_n(|\tilde{x} - \tilde{y}|)$ for $\tilde{y} \in \partial E$.

Write $\tilde{p}_1 := J(p_1) = (t, -t/\sqrt{3}, 0')$, $\widetilde{R^2 p_1} := J(R^2 p_1) = (-t, t/\sqrt{3}, 0') = -\tilde{p}_1$, and $\tilde{x}_0 := J(R^{-1} p_1) = (-t, -t/\sqrt{3}, 0')$. Direct calculation gives:
$$|\tilde{x}_0 - \tilde{p}_1| = 2 t, \qquad |\tilde{x}_0 - (-\tilde{p}_1)| = \frac{2 t}{\sqrt{3}}, \qquad |\tilde{x}_0| = \frac{2 t}{\sqrt{3}}.$$
Furthermore, for every $\tilde{y} = (y_1, y_2, y') \in \partial E$, we have $1 = y_1^2 + 3 y_2^2 + 2 |y'|^2 \le 3 |\tilde{y}|^2$, hence
$$|\tilde{y}| \ge R_{\mathrm{in}} := \frac{1}{\sqrt{3}} \qquad \forall \tilde{y} \in \partial E,$$
and consequently $|\tilde{x}_0| / R_{\mathrm{in}} = 2 t = \frac{2}{15} < 1$.

Now we bound the harmonic corrector difference $|H_E(\tilde{x}_0, \tilde{p}_1) - H_E(\tilde{x}_0, -\tilde{p}_1)|$. Because $E$ is centrally symmetric ($-E = E$) and $\tilde{y} \mapsto \Phi_n(|\tilde{y}|)$ is even on $\partial E$, uniqueness for the Dirichlet problem yields $H_E(0, -\tilde{y}) = H_E(0, \tilde{y})$ for all $\tilde{y} \in E$; in particular, $H_E(0, \tilde{p}_1) = H_E(0, -\tilde{p}_1)$. By the maximum principle applied to the harmonic function $\tilde{y} \mapsto H_E(\tilde{x}_0, \tilde{y}) - H_E(0, \tilde{y})$ on $E$,
$$\big|H_E(\tilde{x}_0, \tilde{p}_1) - H_E(\tilde{x}_0, -\tilde{p}_1)\big| \le 2 \sup_{\tilde{y} \in E} \big|H_E(\tilde{x}_0, \tilde{y}) - H_E(0, \tilde{y})\big| = 2 \max_{\tilde{y} \in \partial E} \big|\Phi_n(|\tilde{y} - \tilde{x}_0|) - \Phi_n(|\tilde{y}|)\big|.$$
Set $a := |\tilde{x}_0| = 2 t R_{\mathrm{in}} < R_{\mathrm{in}}$. For any $\tilde{y} \in \partial E$, write $R := |\tilde{y}| \ge R_{\mathrm{in}}$. By the triangle inequality, $R - a \le |\tilde{y} - \tilde{x}_0| \le R + a$. Because $\Phi_n$ is strictly decreasing and strictly convex on $(0, \infty)$ ($\Phi_2''(r) = \frac{1}{2\pi r^2} > 0$, $\Phi_n''(r) = c_n (n-2)(n-1) r^{-n} > 0$), we have:
- $\Phi_n(R) - \Phi_n(R + a) \le \Phi_n(R - a) - \Phi_n(R)$, so $|\Phi_n(|\tilde{y} - \tilde{x}_0|) - \Phi_n(R)| \le \Phi_n(R - a) - \Phi_n(R)$;
- $R \mapsto \Phi_n(R - a) - \Phi_n(R)$ is decreasing on $(a, \infty)$ (derivative $\Phi_n'(R - a) - \Phi_n'(R) < 0$), so its maximum over $R \ge R_{\mathrm{in}}$ is attained at $R = R_{\mathrm{in}}$.

Thus
$$\big|H_E(\tilde{x}_0, \tilde{p}_1) - H_E(\tilde{x}_0, -\tilde{p}_1)\big| \le 2 \big(\Phi_n(R_{\mathrm{in}} - a) - \Phi_n(R_{\mathrm{in}})\big).$$
Comparing with the singular part $\Phi_n(2t/\sqrt{3}) - \Phi_n(2t)$:
- **Case $n = 2$:**
  $$\Phi_2(2t/\sqrt{3}) - \Phi_2(2t) = \frac{1}{2\pi} \log\sqrt{3} = \frac{1}{4\pi} \log 3,$$
  whereas
  $$2\big(\Phi_2(R_{\mathrm{in}} - a) - \Phi_2(R_{\mathrm{in}})\big) = -\frac{1}{\pi} \log(1 - 2t) = \frac{1}{\pi} \log\frac{15}{13}.$$
  Since $15^4 = 50625 < 85683 = 3 \cdot 13^4$, we have $\log\frac{15}{13} < \frac{1}{4}\log 3$, and therefore
  $$G_{-\Delta, E}(\tilde{x}_0, \tilde{p}_1) - G_{-\Delta, E}(\tilde{x}_0, -\tilde{p}_1) \le -\frac{1}{4\pi}\log 3 + \frac{1}{\pi}\log\frac{15}{13} < 0.$$
- **Case $n \ge 3$:** Set $m := n - 2 \ge 1$. Using $2t/\sqrt{3} = (2t) R_{\mathrm{in}}$ and $2t = \sqrt{3} (2t) R_{\mathrm{in}}$,
  $$\Phi_n(2t/\sqrt{3}) - \Phi_n(2t) = c_n R_{\mathrm{in}}^{-m} (2t)^{-m} (1 - 3^{-m/2}) = c_n R_{\mathrm{in}}^{-m} \left(\frac{15}{2}\right)^m (1 - 3^{-m/2}),$$
  whereas
  $$2\big(\Phi_n(R_{\mathrm{in}} - a) - \Phi_n(R_{\mathrm{in}})\big) = 2 c_n R_{\mathrm{in}}^{-m} \big((1 - 2t)^{-m} - 1\big) < 2 c_n R_{\mathrm{in}}^{-m} \left(\frac{15}{13}\right)^m.$$
  Since $27 > 25 \implies \frac{1}{\sqrt{3}} < \frac{3}{5} \implies 1 - 3^{-m/2} \ge 1 - \frac{1}{\sqrt{3}} > \frac{2}{5}$, we obtain for every $m \ge 1$:
  $$\frac{\Phi_n(2t/\sqrt{3}) - \Phi_n(2t)}{2\big(\Phi_n(R_{\mathrm{in}} - a) - \Phi_n(R_{\mathrm{in}})\big)} > \frac{\frac{2}{5} (15/2)^m}{2 (15/13)^m} = \frac{1}{5}\left(\frac{13}{2}\right)^m \ge \frac{13}{10} > 1.$$
  Hence $G_{-\Delta, E}(\tilde{x}_0, \tilde{p}_1) - G_{-\Delta, E}(\tilde{x}_0, -\tilde{p}_1) < 0$.

Multiplying by $|\det J| > 0$ gives $G_L(R^{-1} p_1, p_1) - G_L(R^{-1} p_1, R^2 p_1) < 0$ for every $n \ge 2$. $\square$

---

### Step 3 (Localized bump weight and strongly positive kernel)

Define $K_{12}(x, y) := G_L(R^{-1} x, y) - G_L(R^{-1} x, R^2 y)$. Since $p_1$, $R^2 p_1$, and $R^{-1} p_1$ are pairwise separated by at least $2t = \frac{2}{15}$ and lie at distance $\ge 1 - \sqrt{2}/15 > \frac{4}{5}$ from $\partial B_1(0)$, for any $0 < \rho < \frac{t}{4}$ the three closed balls $\overline{B_\rho(p_1)}$, $\overline{B_\rho(R^2 p_1)}$, and $\overline{B_\rho(R^{-1} p_1)}$ are pairwise disjoint subsets of $B_1(0)$. Since $G_L(z, y)$ is smooth away from the diagonal $\{z = y\}$, $K_{12} \in C^\infty(\overline{B_\rho(p_1)} \times \overline{B_\rho(p_1)})$. By Lemma 2 and continuity, we fix $\rho \in (0, t/4)$ and $c_0 > 0$ such that
$$-K_{12}(x, y) \ge c_0 > 0 \qquad \forall x, y \in \overline{B_\rho(p_1)}.$$

Set $U := B_{\rho/2}(p_1)$ and define the standard smooth bump function $\psi \in C_c^\infty(B_\rho(p_1))$ by
$$\psi(x) := \begin{cases} \exp\!\left(-\dfrac{1}{(\rho/2)^2 - |x - p_1|^2}\right) & \text{if } |x - p_1| < \rho/2, \\ 0 & \text{if } |x - p_1| \ge \rho/2. \end{cases}$$
Then $\psi \in C_c^\infty(B_1(0))$, $\psi \ge 0$, and $\{x \in \mathbb{R}^n : \psi(x) > 0\} = U$. Define the $R^2$-invariant nonnegative smooth weight
$$\Phi_1(x) := \psi(x) + \psi(R^2 x) \in C_c^\infty(B_1(0)).$$
Note that $\mathrm{supp}(\psi) = \overline{U}$ and $\mathrm{supp}(\psi \circ R^2) = R^2 \overline{U}$ are disjoint.

---

### Step 4 (Krein–Rutman simplicity for the reduced integral operator $S_0$)

Define the linear integral operators $S_0, R_0$ on $C(\overline{U})$ (and on $L^2(U)$ and $L^2(U, \psi\, dx)$) by
$$(S_0 f)(x) := \int_U \big(-K_{12}(x, y)\big) \psi(y) f(y)\, dy, \qquad (R_0 h)(y) := \int_U \big(-K_{12}(x, y)\big) \psi(x) h(x)\, dx.$$

**Lemma 3.** *The spectral radius $\mu_0 := r(S_0)$ is strictly positive and is an isolated, algebraically simple eigenvalue of $S_0$ on $L^2(U)$ (complexified), i.e., $\dim \ker(\mu_0 I - S_0)^k = 1$ for every $k \ge 1$.*

*Proof.* Since $-K_{12} \in C^\infty(\overline{U} \times \overline{U})$ and $\psi \in C(\overline{U})$, the Cauchy–Schwarz inequality gives
$$|(S_0 f)(x)| \le \|K_{12}\|_{L^\infty(\overline{U} \times \overline{U})} \left(\int_U \psi(y)\, dy\right)^{1/2} \|f\|_{L^2(U, \psi\, dx)}$$
and similarly for $|\nabla_x (S_0 f)(x)|$. By the Arzelà–Ascoli theorem, $S_0$ and $R_0$ map $L^2(U, \psi\, dx)$ compactly into $C(\overline{U})$ (and hence are compact on $C(\overline{U})$, $L^2(U)$, and $L^2(U, \psi\, dx)$). Moreover, for any $\lambda \neq 0$ and any $k \ge 1$, every $f \in L^2(U)$ with $(\lambda I - S_0)^k f = 0$ lies in $C(\overline{U}) \subset L^2(U, \psi\, dx)$ (by induction on $k$, since $S_0(L^2(U)) \subset C(\overline{U})$). Therefore $S_0$ has identical nonzero spectrum and generalized eigenspaces on $C(\overline{U})$, $L^2(U)$, and $L^2(U, \psi\, dx)$.

On the Banach space $C(\overline{U})$ with positive cone $C_+(\overline{U}) = \{f \in C(\overline{U}) : f \ge 0\}$, both $S_0$ and $R_0$ are *strongly positive*: if $f \in C_+(\overline{U}) \setminus \{0\}$, then $f > 0$ on a nonempty open subset of $U$ where $\psi > 0$, so for every $x \in \overline{U}$,
$$(S_0 f)(x) \ge c_0 \int_U \psi(y) f(y)\, dy > 0,$$
meaning $S_0(C_+(\overline{U}) \setminus \{0\}) \subset \mathrm{int}(C_+(\overline{U}))$, and identically for $R_0$.

By the Strong Krein–Rutman theorem (Deimling, *Nonlinear Functional Analysis*, Theorem 19.3; Krein–Rutman 1948, Theorem 6.3), $\mu_0 := r(S_0) > 0$ is an eigenvalue of $S_0$ with an eigenfunction $f_0 \in C(\overline{U})$ satisfying $f_0(x) > 0$ for all $x \in \overline{U}$. On the weighted Hilbert space $L^2(U, \psi\, dx)$, Fubini's theorem gives
$$\langle S_0 f, h \rangle_\psi := \int_U (S_0 f)(x) \overline{h(x)} \psi(x)\, dx = \int_U f(y) \overline{(R_0 h)(y)} \psi(y)\, dy = \langle f, R_0 h \rangle_\psi,$$
so $R_0 = S_0^*$ on $L^2(U, \psi\, dx)$, whence $r(R_0) = r(S_0) = \mu_0 > 0$. Applying the Krein–Rutman theorem to $R_0$ on $C(\overline{U})$ yields an eigenfunction $h_0 \in C(\overline{U})$ with $h_0(y) > 0$ for all $y \in \overline{U}$ and $R_0 h_0 = \mu_0 h_0$.

We confirm geometric and algebraic simplicity directly:
1. *Geometric simplicity:* Let $f \in C(\overline{U})$ be any real-valued eigenfunction with $S_0 f = \mu_0 f$, $f \not\equiv 0$. Replacing $f$ by $-f$ if necessary, assume $\max_{\overline{U}} f > 0$. Set $t_* := \min\{f_0(x)/f(x) : x \in \overline{U},\; f(x) > 0\} > 0$. Then $w := f_0 - t_* f \in C_+(\overline{U})$ satisfies $S_0 w = \mu_0 w$ and vanishes at some $x_* \in \overline{U}$. If $w \not\equiv 0$, strong positivity gives $0 = \mu_0 w(x_*) = (S_0 w)(x_*) \ge c_0 \int_U \psi w > 0$, a contradiction. Thus $w \equiv 0$, so $f = t_*^{-1} f_0$. Since $S_0$ commutes with complex conjugation, splitting any complex eigenfunction into real and imaginary parts gives $\ker(\mu_0 I - S_0) = \mathbb{C} f_0$.
2. *Algebraic simplicity:* Suppose $(\mu_0 I - S_0)^2 f = 0$ in $L^2(U)$. Set $g := (\mu_0 I - S_0) f$. Then $g \in \ker(\mu_0 I - S_0) = \mathbb{C} f_0$, so $g = c f_0$ for some $c \in \mathbb{C}$, and both $f, g \in C(\overline{U}) \subset L^2(U, \psi\, dx)$. Taking the weighted inner product with $h_0$:
   $$c \int_U f_0(x) h_0(x) \psi(x)\, dx = \langle (\mu_0 I - S_0) f, h_0 \rangle_\psi = \langle f, (\mu_0 I - R_0) h_0 \rangle_\psi = 0.$$
   Since $f_0 > 0$, $h_0 > 0$ on $\overline{U}$ and $\psi > 0$ on $U$, we have $\int_U f_0 h_0 \psi\, dx > 0$, forcing $c = 0$ and hence $(\mu_0 I - S_0) f = 0$. By induction, $\ker(\mu_0 I - S_0)^k = \mathbb{C} f_0$ for all $k \ge 1$. $\square$

---

### Step 5 (Sylvester factorization on $\mathcal{H}_{\mathrm{odd}}^{\mathbb{C}}$)

Let $\mathcal{H}_{\mathrm{odd}}^{\mathbb{C}} := \{u \in L^2(D; \mathbb{C}) : U_{R^2} u = -u\}$ be the complexified odd subspace, and define the compact bounded linear operator $A_0 : \mathcal{H}_{\mathrm{odd}}^{\mathbb{C}} \to \mathcal{H}_{\mathrm{odd}}^{\mathbb{C}}$ by
$$A_0 u := L^{-1}\big(\Phi_1 \cdot U_{R^{-1}} u\big).$$
(Note that $\Phi_1 \circ R^2 = \Phi_1$, $U_{R^2} U_{R^{-1}} u = U_{R^{-1}} U_{R^2} u = -U_{R^{-1}} u$, and $L^{-1}$ commutes with $U_{R^2}$, so $A_0$ indeed maps $\mathcal{H}_{\mathrm{odd}}^{\mathbb{C}}$ into itself.)

Define bounded linear operators $\Gamma : \mathcal{H}_{\mathrm{odd}}^{\mathbb{C}} \to L^2(U; \mathbb{C})$ and $E : L^2(U; \mathbb{C}) \to \mathcal{H}_{\mathrm{odd}}^{\mathbb{C}}$ by
$$(\Gamma u)(x) := u(R^{-1} x) \quad (x \in U), \qquad (E f)(z) := \int_U \big(G_L(z, y) - G_L(z, R^2 y)\big) \psi(y) f(y)\, dy \quad (z \in D).$$
(Note that $E f = L^{-1}(\tilde{f})$ where $\tilde{f} = \psi f$ on $U$, $\tilde{f}(y) = -\psi(R^2 y) f(R^2 y)$ on $R^2 U$, and $\tilde{f} = 0$ elsewhere; since $\tilde{f} \in \mathcal{H}_{\mathrm{odd}}^{\mathbb{C}}$, $E f \in \mathcal{H}_{\mathrm{odd}}^{\mathbb{C}}$.)

**Lemma 4.** *$A_0 = E \Gamma$ and $-S_0 = \Gamma E$. Consequently, $-\mu_0 < 0$ is an isolated, algebraically simple eigenvalue of $A_0$ on $\mathcal{H}_{\mathrm{odd}}^{\mathbb{C}}$.*

*Proof.* For any $u \in \mathcal{H}_{\mathrm{odd}}^{\mathbb{C}}$ and $z \in D$, since $\overline{U} \cap R^2 \overline{U} = \emptyset$ and $R^2$ is measure-preserving,
$$(A_0 u)(z) = \int_U G_L(z, y) \psi(y) u(R^{-1} y)\, dy + \int_{R^2 U} G_L(z, y) \psi(R^2 y) u(R^{-1} y)\, dy.$$
Substituting $y = R^2 w$ ($w \in U$) in the second integral and using $u(R^{-1} R^2 w) = u(R^2 R^{-1} w) = -u(R^{-1} w) = -(\Gamma u)(w)$ gives
$$(A_0 u)(z) = \int_U \big(G_L(z, y) - G_L(z, R^2 y)\big) \psi(y) (\Gamma u)(y)\, dy = (E \Gamma u)(z).$$
Conversely, for any $f \in L^2(U; \mathbb{C})$ and $x \in U$,
$$(\Gamma E f)(x) = (E f)(R^{-1} x) = \int_U \big(G_L(R^{-1} x, y) - G_L(R^{-1} x, R^2 y)\big) \psi(y) f(y)\, dy = -(S_0 f)(x).$$

Now let $\lambda := -\mu_0 \neq 0$ and $k \ge 1$. For any $u \in \ker(A_0 - \lambda I)^k$, we have $(-S_0 - \lambda I)^k (\Gamma u) = \Gamma (A_0 - \lambda I)^k u = 0$, so $\Gamma$ maps $\ker(A_0 - \lambda I)^k$ into $\ker(-S_0 - \lambda I)^k = \ker(\mu_0 I - S_0)^k$.
- *Injectivity:* If $u \in \ker(A_0 - \lambda I)^k$ and $\Gamma u = 0$, then $A_0 u = E \Gamma u = 0$, so $0 = (A_0 - \lambda I)^k u = (-\lambda)^k u$, forcing $u = 0$.
- *Surjectivity:* For any $f \in \ker(-S_0 - \lambda I)^k = \mathbb{C} f_0$, set $u := -\mu_0^{-1} E f \in \mathcal{H}_{\mathrm{odd}}^{\mathbb{C}}$; then $(A_0 - \lambda I) u = -\mu_0^{-1} E(-S_0 - \lambda I) f = 0$ and $\Gamma u = -\mu_0^{-1} (-S_0 f) = f$.

Thus $\dim \ker(A_0 + \mu_0 I)^k = \dim \ker(\mu_0 I - S_0)^k = 1$ for every $k \ge 1$. Since $A_0$ is compact and $-\mu_0 \neq 0$, $-\mu_0$ is an isolated, algebraically simple eigenvalue of $A_0$. $\square$

---

### Step 6 (Perturbation to strictly positive smooth weights and elliptic regularity)

For each $\varepsilon > 0$, define the strictly positive, $R^2$-invariant smooth function
$$a_\varepsilon(x) := \Phi_1(x) + \varepsilon \in C^\infty(\overline{D}), \qquad a_\varepsilon(x) \ge \varepsilon > 0 \quad \forall x \in \overline{D},$$
and the compact bounded linear operator $T_\varepsilon : \mathcal{H}_{\mathrm{odd}}^{\mathbb{C}} \to \mathcal{H}_{\mathrm{odd}}^{\mathbb{C}}$ by
$$T_\varepsilon u := L^{-1}\big(a_\varepsilon \cdot U_{R^{-1}} u\big) = A_0 u + \varepsilon L^{-1} U_{R^{-1}} u.$$
Clearly $\|T_\varepsilon - A_0\|_{\mathcal{B}(\mathcal{H}_{\mathrm{odd}}^{\mathbb{C}})} \le \varepsilon \|L^{-1}\| \to 0$ as $\varepsilon \to 0^+$.

Choose $r \in (0, \mu_0 / 2)$ such that $\overline{D(-\mu_0, r)} \cap \sigma(A_0) = \{-\mu_0\}$, and let $\gamma := \partial D(-\mu_0, r)$ be positively oriented. By compactness of $\gamma \subset \rho(A_0)$, $M_\gamma := \sup_{\zeta \in \gamma} \|(\zeta I - A_0)^{-1}\| < \infty$. For any $\varepsilon > 0$ with $\varepsilon \|L^{-1}\| < (2 M_\gamma)^{-1}$, the Neumann series shows $\gamma \subset \rho(T_\varepsilon)$ and the Riesz spectral projections
$$P_0 := \frac{1}{2\pi i} \oint_\gamma (\zeta I - A_0)^{-1}\, d\zeta, \qquad P_\varepsilon := \frac{1}{2\pi i} \oint_\gamma (\zeta I - T_\varepsilon)^{-1}\, d\zeta$$
satisfy $\|P_\varepsilon - P_0\| \to 0$ as $\varepsilon \to 0^+$. Fix $\varepsilon > 0$ small enough that $\|P_\varepsilon - P_0\| < 1$. Then $\dim \mathrm{Ran}(P_\varepsilon) = \dim \mathrm{Ran}(P_0) = 1$ (since $\|P_\varepsilon - P_0\| < 1$ implies $P_\varepsilon|_{\mathrm{Ran}(P_0)}$ and $P_0|_{\mathrm{Ran}(P_\varepsilon)}$ are both injective).

Since $\mathrm{Ran}(P_\varepsilon)$ is a $1$-dimensional $T_\varepsilon$-invariant subspace whose spectrum is $\sigma(T_\varepsilon) \cap D(-\mu_0, r)$, $T_\varepsilon$ has a *unique* eigenvalue $\lambda(\varepsilon)$ in $D(-\mu_0, r)$ (of algebraic multiplicity $1$). Because $L$, $a_\varepsilon$, and $R^{-1}$ are real, $T_\varepsilon$ commutes with pointwise complex conjugation, so $\overline{\lambda(\varepsilon)}$ is also an eigenvalue of $T_\varepsilon$ in the symmetric disk $D(-\mu_0, r)$. Uniqueness forces $\overline{\lambda(\varepsilon)} = \lambda(\varepsilon) \in \mathbb{R}$, and since $r < \mu_0/2$, we have
$$\lambda(\varepsilon) < -\frac{\mu_0}{2} < 0.$$

Let $w \in \mathrm{Ran}(P_\varepsilon) \setminus \{0\}$. Then $T_\varepsilon w = \lambda(\varepsilon) w$ and $T_\varepsilon \overline{w} = \lambda(\varepsilon) \overline{w}$, so at least one of $\mathrm{Re}(w)$ or $\mathrm{Im}(w)$ is a nonzero *real-valued* eigenfunction $u_\varepsilon \in \mathcal{H}_{\mathrm{odd}} \setminus \{0\}$ satisfying
$$L^{-1}\big(a_\varepsilon \cdot U_{R^{-1}} u_\varepsilon\big) = \lambda(\varepsilon) u_\varepsilon.$$
Setting
$$a(x) := \frac{a_\varepsilon(x)}{-\lambda(\varepsilon)} = \frac{\Phi_1(x) + \varepsilon}{-\lambda(\varepsilon)} \in C^\infty(\overline{D}),$$
we have $a(x) \ge \frac{\varepsilon}{-\lambda(\varepsilon)} > 0$ on $\overline{D}$, $a \circ R^2 = a$, and
$$L u_\varepsilon = -a \cdot U_{R^{-1}} u_\varepsilon, \qquad u_\varepsilon \in \mathcal{D}(L) = H^2(D) \cap H_0^1(D).$$
Because $L$ is a constant-coefficient elliptic operator on the $C^\infty$ domain $D = B_1(0)$, $a \in C^\infty(\overline{D})$, and $U_{R^{-1}}$ preserves $H^m(D)$, standard global elliptic regularity (Evans, *Partial Differential Equations*, §6.3, Theorem 5; Gilbarg–Trudinger, Theorem 8.13) inductively yields $u_\varepsilon \in H^{2k}(D) \cap H_0^1(D)$ for every integer $k \ge 1$. By Sobolev embedding, $u_\varepsilon \in C^\infty(\overline{D})$ with $u_\varepsilon|_S = 0$.

Finally, set $u := u_\varepsilon$, $v := U_{R^{-1}} u_\varepsilon$, and $b := U_{R^{-1}} a$. By Lemma 1(2), $u, v \in C^\infty(\overline{D}) \setminus \{0\}$ and $a, b \in C^\infty(\overline{D})$ with $a > 0, b > 0$ on $\overline{D}$ satisfy
$$L u + a(x) v = 0 \quad \text{in } D, \qquad -b(x) u + M v = 0 \quad \text{in } D, \qquad u = v = 0 \quad \text{on } S.$$
This completes the proof. $\blacksquare$

---

### Remark (Why Dimension $n = 1$ Differs Sharply from $n \ge 2$)

In dimension $n = 1$ (where Ramm cites López-Gómez [LG] for uniqueness), the Dirichlet Green's functions $G_L(x, y)$ and $G_M(x, y)$ of any strictly positive second-order Sturm–Liouville operators on $(0, 1)$ are *totally positive oscillation kernels* (Gantmacher–Krein). Multiplication by strictly positive weights $a(x), b(x)$ preserves total positivity, and by the continuous Cauchy–Binet composition formula the composed kernel of $K = L^{-1} a M^{-1} b$ is again a strictly totally positive oscillation kernel; by the Gantmacher–Krein theorem, *every* eigenvalue of $K$ is strictly positive and real, so $-1 \notin \sigma(K)$ and $(*)$ always forces $u = v = 0$.

In dimension $n \ge 2$, Dirichlet Green's functions are no longer totally positive, and even for *constant-coefficient* elliptic operators $L, M$ on the unit ball, anisotropic Green's functions can exhibit strictly signed antisymmetric cross-couplings $G_L(R^{-1} x, y) - G_L(R^{-1} x, R^2 y) < 0$, allowing $-1 \in \sigma(L^{-1} a M^{-1} b)$ via our $90^\circ$-rotation Krein–Rutman construction.

---

## 5. Verification Summary (`verify.py`)

Executed `python -O -W error scratch\strike_u28_gemini\verify.py` (exit code 0, zero warnings):
- **[1] Algebraic & geometric identities:** Verified $R A R^T = B$, $R^2 A (R^2)^T = A$, $J A J^T = I_n$, $J(R^2 p_1) = -J(p_1)$, $|\tilde{x}_0 - \tilde{p}_1| = 2t$, $|\tilde{x}_0 - \widetilde{R^2 p_1}| = 2t/\sqrt{3}$, $|\tilde{x}_0|/R_{\mathrm{in}} = 2t$ for $n \in \{2, 3, 4, 5, 10\}$.
- **[2] Exact Green's sign inequalities:** Verified $15^4 = 50625 < 85683 = 3 \cdot 13^4$ for $n = 2$ (gap $\ge 0.041874 > 0$), and $2((15/13)^m - 1) < (15/2)^m (1 - 3^{-m/2})$ for $m = 1, \dots, 50$ ($n = 3, \dots, 52$; minimum RHS/LHS ratio $= 10.3021$ at $n = 3$).
- **[3] 2D unit disk finite-difference verification ($L = -\partial_1^2 - 3\partial_2^2$, $M = -3\partial_1^2 - \partial_2^2$):**
  - $M = 25$ ($n = 517$ interior pts): $\max_{\overline{U}\times\overline{U}} K_{12} = -0.02095 < 0$, $\mu_0 = r(S_0) = r(R_0) = 1.495091 \times 10^{-4}$ (matching $-\lambda_0(A_0)$ to $< 10^{-11}$), perturbed odd negative eigenvalue $\lambda(\varepsilon) = -1.368161 \times 10^{-4}$, $\min a = 0.7309 > 0$, PDE relative residuals $3.02 \times 10^{-14}$ and $3.03 \times 10^{-14}$.
  - $M = 35$ ($n = 1005$ interior pts): $\max K_{12} = -0.01389 < 0$, $\mu_0 = 1.525039 \times 10^{-4}$, $\lambda(\varepsilon) = -1.399730 \times 10^{-4}$, $\min a = 0.7144 > 0$, relative residuals $1.46 \times 10^{-14}$ and $1.46 \times 10^{-14}$.
- **[4] 3D unit ball finite-difference verification ($L = -\partial_1^2 - 3\partial_2^2 - 2\partial_3^2$):**
  - $M = 11$ ($n = 895$ interior pts): $K_{12}(p_1, p_1) = -0.02957 < 0$, $\lambda_{\mathrm{3D}} = -1.469964 \times 10^{-4}$, $\min a = 0.6803 > 0$, relative residuals $3.97 \times 10^{-15}$ and $3.96 \times 10^{-15}$.
- **[5] 1D Sturm–Liouville contrast:** 200/200 random 1D Sturm–Liouville pairs had strictly positive real eigenvalues, confirming the López-Gómez 1D contrast.

---

## 6. Lean 4 Formalization Blueprint

Because the proof separates cleanly into elementary algebraic/geometric/spectral lemmas and standard PDE/Banach-space theorems, a clean Lean 4 formalization splits into two layers:

1. **Fully Elementary Core (immediately formalizable in Mathlib with zero axioms):**
   - `RotationIntertwining.lean`: Define $R, R^{-1}, R^2, A, B, J$ on `EuclideanSpace ℝ (Fin n)` ($n \ge 2$), prove $R A R^T = B$, $R^2 A (R^2)^T = A$, $J A J^T = I_n$, $J(R^2 p_1) = -J(p_1)$, and all distance identities for $p_1 = (1/15, -1/15, 0, \dots, 0)$.
   - `GreenSignInequality.lean`: Prove the exact inequalities $15^4 < 3 \cdot 13^4 \implies \log(15/13) < \frac{1}{4}\log 3$ (for $n = 2$) and $2((15/13)^m - 1) < (15/2)^m (1 - 3^{-m/2})$ for all $m \ge 1$ (for $n \ge 3$), plus monotonicity/convexity of $\Phi_n(r)$ on $(0, \infty)$.
   - `SylvesterFactorization.lean`: For any bounded linear maps $E : Y \to X$, $\Gamma : X \to Y$ between complex Banach spaces and any $\lambda \neq 0$, prove $\ker(E\Gamma - \lambda I)^k \cong \ker(\Gamma E - \lambda I)^k$ for all $k \ge 1$.
   - `ProjectionRankStability.lean`: Prove that for continuous projections $P, Q$ on a Banach space with $\|P - Q\| < 1$, $\mathrm{rank}(P) = \mathrm{rank}(Q)$, and deduce reality of a unique isolated simple eigenvalue inside a conjugate-symmetric disk for any operator commuting with an antilinear involution.
   - `SimplicityFromAdjoint.lean`: Prove the 8-line deduction of geometric and algebraic simplicity of $\mu_0$ from a strictly positive eigenfunction $f_0$ of $S_0$ and $h_0$ of its $\psi$-weighted adjoint $R_0$.

2. **Standard Functional-Analysis / Elliptic-PDE Infrastructure (either built in Lean or isolated as explicitly documented classical interfaces):**
   - Existence, smoothness off the diagonal, central symmetry, and maximum principle for the Dirichlet Green's function $G_{-\Delta, E}$ on the smooth ellipsoid $E = J(B_1(0))$ (standard elliptic PDE theory, Evans §6.3 / Gilbarg–Trudinger Ch. 8).
   - Strong Krein–Rutman theorem for compact strongly positive operators on $C(\overline{U})$.
   - Riesz functional calculus for isolated eigenvalues of compact operators on Banach spaces (Kato Ch. IV).
   - Global $H^{2k}$ elliptic regularity bootstrapping on $B_1(0)$ to $C^\infty(\overline{B_1(0)})$.

*(Note: A finite-dimensional discrete version — exhibiting the exact $4\times 4$ symmetric M-matrix counterexample or discrete 2D Laplacian counterexample — is already 100% formalizable with zero external PDE axioms as a companion sanity theorem, while the full PDE theorem above is the genuine continuous counterexample answering Ramm's Problem 2 verbatim.)*

---

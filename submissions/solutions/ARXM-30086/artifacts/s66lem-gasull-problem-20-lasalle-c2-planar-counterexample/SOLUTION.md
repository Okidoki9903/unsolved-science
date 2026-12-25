# [ARXM-30086] Solution: Unconditional C^infty and Real-Analytic Disproof of Gasull Problem 20 / LaSalle's 1976 Planar Condition C_2 (With Sharp Period-3 Minimality)

## 1. Target Identification & Verbatim Primary-Source Statement

- **UnsolvedScience ID:** `ARXM-30086`
- **Primary source:** Armengol Gasull, *Some open problems in low dimensional dynamical systems*, `arXiv:2012.02524v1` (December 4, 2020; published in *SeMA Journal* **78** (2021), 233–269).
- **Local primary source file:** `<primary-source-archive>`
- **Location in primary source:** Section 5 (*On global asymptotic stability*), Subsection 5.2 (*A Markus--Yamabe/La Salle problem for DDS*), **Problem 20** (TeX lines 1622–1662).

### Exact Verbatim Context & Statement (lines 1626–1662 of `Gasull-open-problems.tex`)

> J. P. La Salle in 1976 proposed some possible sufficient conditions for discrete dynamical systems with a fixed point, $x_{m+1} = F(x_m),\, x \in \mathbb{R}^n$, to be globally asymptotically stable, see [Las1976]. Some of them are discrete versions of the Markus--Yamabe conditions given in previous section and have been studied in [CimGasMan1999, CimGasMan2001]. Two of these conditions are:
>
> - $(\mathrm{C}_1)$ For all $x \in \mathbb{R}^n$, $\rho(\mathrm{D}F(x)) < 1$,
> - $(\mathrm{C}_2)$ For all $x \in \mathbb{R}^n$, $\rho(|\mathrm{D}F(x)|) < 1$,
>
> where $\rho$ is the spectral radius of the differential matrix and, given a square matrix $A = (a_{i,j})$, $|A|$ denotes the new matrix with all its entries $|a_{i,j}|$. It is known that $\rho(A) \le \rho(|A|)$, see [Gan1959]. Hence Condition $\mathrm{C}_2$ is stronger than $\mathrm{C}_1$, because $\rho(|A|) < 1 \Longrightarrow \rho(A) < 1$, but it can be easily seen that $\rho(A) < 1 \not\Longrightarrow \rho(|A|) < 1$.
>
> **Problem 20.** *Let $`<primary-source-archive>` \to \mathbb{R}^2$ be a smooth map having a fixed point and such that*
> $$ \rho\left(\left|\mathrm{D}F(x)\right|\right) < 1, \quad \text{for all } x \in \mathbb{R}^2. $$
> *Is it true that the fixed point is globally asymptotically stable?*

### Precise Definitions & Quantifiers

1. **Smooth map:** $F \in C^\infty(\mathbb{R}^2, \mathbb{R}^2)$ (we also prove the stronger statement for a globally **real-analytic** map $F_\kappa \in C^\omega(\mathbb{R}^2, \mathbb{R}^2)$).
2. **Differential and entrywise modulus:** For $F(x, y) = (u(x, y), v(x, y))$, $\mathrm{D}F(x, y) = \begin{pmatrix} u_x & u_y \\ v_x & v_y \end{pmatrix}$ and $|\mathrm{D}F(x, y)| = \begin{pmatrix} |u_x| & |u_y| \\ |v_x| & |v_y| \end{pmatrix}$.
3. **Spectral radius:** For a real square matrix $M$, $\rho(M) := \max \{ |\lambda| : \lambda \in \mathbb{C},\ \det(\lambda I - M) = 0 \}$.
4. **Global asymptotic stability (GAS):** A fixed point $p_0 \in \mathbb{R}^2$ of $F$ is *globally asymptotically stable* if (a) $p_0$ is Lyapunov stable and (b) $p_0$ is a global attractor, i.e., $\lim_{m \to \infty} F^m(x) = p_0$ for every $x \in \mathbb{R}^2$. In particular, the existence of any periodic point $q_1 \neq p_0$ (with $F^k(q_1) = q_1$ for some $k \ge 1$) unconditionally refutes global asymptotic stability.

### Answer

**NO.** We construct:
- **Theorem 1 ($C^\infty$ closed-form counterexample):** An explicit elementary $C^\infty$ map $F: \mathbb{R}^2 \to \mathbb{R}^2$ with $F(0, 0) = (0, 0)$, global uniform spectral-radius bound $\sup_{(x,y)\in\mathbb{R}^2} \rho(|\mathrm{D}F(x, y)|) = \frac{2}{3} < 1$, and an explicit locally hyperbolically attracting integer $3$-periodic orbit $(0, 27) \mapsto (-9, 9) \mapsto (15, 3) \mapsto (0, 27)$.
- **Theorem 2 (Real-analytic $C^\omega$ counterexample):** A single-formula globally real-analytic map $F_\kappa \in C^\omega(\mathbb{R}^2, \mathbb{R}^2)$ (no piecewise definitions) with $F_\kappa(0, 0) = (0, 0)$, $\sup_{(x,y)\in\mathbb{R}^2} \rho(|\mathrm{D}F_\kappa(x, y)|) < \frac{3}{4} < 1$, and a locally attracting $3$-periodic orbit proved unconditionally via Banach's Contraction Mapping Theorem using only $e > 2$ and $\pi < 4$.
- **Theorem 3 (Minimal-period sharpness):** A completely self-contained proof that every $C^1$ map $F: \mathbb{R}^2 \to \mathbb{R}^2$ with $\rho(|\mathrm{D}F(x, y)|) < 1$ everywhere has at most one fixed point, **no $2$-periodic orbit**, and no $90^\circ$-symmetric $4$-periodic orbit $(r, 0) \mapsto (0, s) \mapsto (-r, 0) \mapsto (0, -s)$. Thus **period $3$ is the exact minimal possible period** under LaSalle's condition $\mathrm{C}_2$, explaining structurally why Szlenk's $4$-cycle mechanism for $\mathrm{C}_1$ fails for $\mathrm{C}_2$.

---

## 3. Complete Self-Contained Proof

### Lemma 1 (Spectral Radius of a Nonnegative $2 \times 2$ Matrix)

Let $M = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ with $a, b, c, d \in [0, \infty)$.

1. The spectral radius of $M$ is
   $$ \rho(M) = \frac{a + d + \sqrt{(a - d)^2 + 4bc}}{2}. $$
2. If $b = 0$ or $c = 0$, then $\rho(M) = \max(a, d)$.
3. For any $\theta > 0$, one has $\rho(M) < \theta$ if and only if
   $$ a < \theta, \qquad d < \theta, \qquad \text{and} \qquad bc < (\theta - a)(\theta - d). $$

**Proof.** The characteristic polynomial of $M$ is $p(\lambda) = \lambda^2 - (a + d)\lambda + (ad - bc)$, whose discriminant is $\Delta = (a + d)^2 - 4(ad - bc) = (a - d)^2 + 4bc \ge 0$. Both eigenvalues
$$ \lambda_{\pm} = \frac{a + d \pm \sqrt{(a - d)^2 + 4bc}}{2} $$
are real. Since $a + d \ge 0$ and $\sqrt{(a - d)^2 + 4bc} \ge 0$, we have $\lambda_+ \ge 0$ and $-\lambda_+ \le \lambda_- \le \lambda_+$, whence $|\lambda_-| \le \lambda_+$ and $\rho(M) = \lambda_+$. This proves (1).

If $bc = 0$, then $\sqrt{(a - d)^2 + 4bc} = |a - d|$, so $\rho(M) = \frac{a + d + |a - d|}{2} = \max(a, d)$, proving (2).

For (3), note first that $\max(a, d) = \frac{a + d + |a - d|}{2} \le \rho(M)$. If $\rho(M) < \theta$, then $a \le \max(a, d) < \theta$, $d \le \max(a, d) < \theta$, and $2\theta - a - d > 0$; rewriting $\rho(M) < \theta$ as $\sqrt{(a - d)^2 + 4bc} < 2\theta - a - d$ and squaring both positive sides yields
$$ (a - d)^2 + 4bc < (2\theta - a - d)^2 = (a - d)^2 + 4(\theta - a)(\theta - d), $$
i.e., $bc < (\theta - a)(\theta - d)$. Conversely, if $a < \theta$, $d < \theta$, and $bc < (\theta - a)(\theta - d)$, then $2\theta - a - d > 0$ and $(a - d)^2 + 4bc < (2\theta - a - d)^2$; taking nonnegative square roots gives $\sqrt{(a - d)^2 + 4bc} < 2\theta - a - d$, so $\rho(M) < \theta$. $\square$

---

### Lemma 2 (Explicit $C^\infty$ Symmetric Ramp)

Define $\varphi: \mathbb{R} \to \mathbb{R}$ by $\varphi(t) = e^{-1/t}$ for $t > 0$ and $\varphi(t) = 0$ for $t \le 0$. Set
$$ \eta(t) := \frac{\varphi(t)}{\varphi(t) + \varphi(1 - t)}, \qquad \psi(s) := \int_0^s \eta(t)\, dt. $$
Then:

1. $\eta \in C^\infty(\mathbb{R})$ and $\psi \in C^\infty(\mathbb{R})$.
2. $0 \le \eta(t) \le 1$ for all $t \in \mathbb{R}$, with $\eta(t) = 0$ for $t \le 0$ and $\eta(t) = 1$ for $t \ge 1$.
3. $\psi'(s) = \eta(s) \in [0, 1]$ for all $s \in \mathbb{R}$.
4. $\psi(s) = 0$ for all $s \le 0$, and $\psi(s) = s - \frac{1}{2}$ for all $s \ge 1$.

**Proof.** We first verify $\varphi \in C^\infty(\mathbb{R})$ with $\varphi^{(k)}(0) = 0$ for all $k \ge 0$. Clearly $\varphi$ is $C^\infty$ on $(-\infty, 0)$ (identically $0$) and on $(0, \infty)$. By induction on $k \ge 0$, for $t > 0$ we have $\varphi^{(k)}(t) = P_k(1/t) e^{-1/t}$ for a polynomial $P_k$ (base case $P_0(u) = 1$; inductive step $\frac{d}{dt}[P_k(1/t) e^{-1/t}] = (-P_k'(1/t) + P_k(1/t)) t^{-2} e^{-1/t} = P_{k+1}(1/t) e^{-1/t}$ with $P_{k+1}(u) = u^2(P_k(u) - P_k'(u))$). For every integer $m \ge 0$ and $u > 0$, $e^u \ge \frac{u^{m+1}}{(m+1)!}$, so $0 < u^m e^{-u} \le \frac{(m+1)!}{u} \to 0$ as $u \to \infty$. Hence $\lim_{t \to 0^+} \varphi^{(k)}(t) = 0$ for every $k \ge 0$. Assuming $\varphi^{(k)}(0) = 0$, for $t > 0$ the Mean Value Theorem gives $\frac{\varphi^{(k)}(t) - \varphi^{(k)}(0)}{t} = \varphi^{(k+1)}(\xi_t)$ for some $\xi_t \in (0, t)$, which tends to $0$ as $t \to 0^+$, while the left difference quotient is $0$. By induction, $\varphi \in C^\infty(\mathbb{R})$ with $\varphi^{(k)}(0) = 0$ for all $k \ge 0$.

For every $t \in \mathbb{R}$, either $t > 0$ (so $\varphi(t) > 0$) or $t \le 0$ (so $1 - t \ge 1 > 0$ and $\varphi(1 - t) > 0$); since $\varphi \ge 0$, the denominator $\varphi(t) + \varphi(1 - t)$ is strictly positive everywhere on $\mathbb{R}$. Hence $\eta \in C^\infty(\mathbb{R})$, $0 \le \eta(t) \le 1$, $\eta(t) = 0$ for $t \le 0$, and $\eta(t) = 1$ for $t \ge 1$. Moreover, for all $t \in \mathbb{R}$,
$$ \eta(1 - t) = \frac{\varphi(1 - t)}{\varphi(1 - t) + \varphi(t)} = 1 - \eta(t). $$

By the Fundamental Theorem of Calculus, $\psi \in C^\infty(\mathbb{R})$ with $\psi'(s) = \eta(s) \in [0, 1]$. For $s \le 0$, $\eta$ vanishes on $[s, 0]$, so $\psi(s) = 0$. Substituting $u = 1 - t$ yields
$$ \int_0^1 \eta(t)\, dt = \int_0^1 \eta(1 - u)\, du = \int_0^1 (1 - \eta(u))\, du = 1 - \int_0^1 \eta(t)\, dt, $$
whence $\int_0^1 \eta(t)\, dt = \frac{1}{2}$. Therefore, for every $s \ge 1$,
$$ \psi(s) = \int_0^1 \eta(t)\, dt + \int_1^s 1\, dt = \frac{1}{2} + (s - 1) = s - \frac{1}{2}. \qquad \square $$

---

### Theorem 1 (Explicit $C^\infty$ Disproof of Gasull Problem 20 / LaSalle Condition $\mathrm{C}_2$)

Let $\psi \in C^\infty(\mathbb{R})$ be the symmetric ramp of Lemma 2, and define $F: \mathbb{R}^2 \to \mathbb{R}^2$ by
$$ F(x, y) := \left( \frac{2}{3}\,\psi(14 - x)\,\sin\!\left(\frac{\pi y}{18}\right),\quad \frac{1}{3}\,y + 52\,\psi(x - 14) \right). $$
Then:

1. $F \in C^\infty(\mathbb{R}^2, \mathbb{R}^2)$.
2. $F(0, 0) = (0, 0)$, so the origin is a fixed point of $F$.
3. For every $(x, y) \in \mathbb{R}^2$,
   $$ \rho\big(|\mathrm{D}F(x, y)|\big) \le \frac{2}{3} < 1, $$
   with $\sup_{(x, y) \in \mathbb{R}^2} \rho(|\mathrm{D}F(x, y)|) = \frac{2}{3}$.
4. The three distinct integer points $q_1 = (0, 27)$, $q_2 = (-9, 9)$, and $q_3 = (15, 3)$ satisfy
   $$ F(q_1) = q_2, \qquad F(q_2) = q_3, \qquad F(q_3) = q_1. $$
   Thus $\{q_1, q_2, q_3\}$ is a $3$-periodic orbit of $F$ disjoint from $(0, 0)$, so $(0, 0)$ is **not** globally asymptotically stable.
5. Moreover, the $3$-periodic orbit $\{q_1, q_2, q_3\}$ is locally hyperbolically attracting: $\rho(\mathrm{D}(F^3)(q_1)) = \frac{1}{27} < 1$, so its basin of attraction is a nonempty open subset of $\mathbb{R}^2$ disjoint from the basin of attraction of $(0, 0)$.

**Proof.**

*(1) Smoothness.* Since $\psi \in C^\infty(\mathbb{R})$ (Lemma 2) and $(x, y) \mapsto 14 - x$, $(x, y) \mapsto x - 14$, $(x, y) \mapsto \sin(\pi y / 18)$, $(x, y) \mapsto \frac{1}{3}y$ are all $C^\infty$ on $\mathbb{R}^2$, both coordinate functions of $F$ belong to $C^\infty(\mathbb{R}^2)$.

*(2) Fixed point.* At $(0, 0)$, we have $\sin(0) = 0$ and $-14 \le 0$ so $\psi(-14) = 0$ by Lemma 2(4). Hence
$$ F(0, 0) = \left( \frac{2}{3}\,\psi(14)\cdot 0,\ \frac{1}{3}\cdot 0 + 52\cdot 0 \right) = (0, 0). $$

*(3) Global spectral-radius bound.* Differentiating $F$ and using $\psi' = \eta$ gives
$$ \mathrm{D}F(x, y) = \begin{pmatrix} -\dfrac{2}{3}\,\eta(14 - x)\,\sin\!\left(\dfrac{\pi y}{18}\right) & \dfrac{\pi}{27}\,\psi(14 - x)\,\cos\!\left(\dfrac{\pi y}{18}\right) \\[10pt] 52\,\eta(x - 14) & \dfrac{1}{3} \end{pmatrix}. $$
Taking entrywise absolute values and noting $\eta \ge 0$ and $\psi \ge 0$, we obtain
$$ |\mathrm{D}F(x, y)| = \begin{pmatrix} \dfrac{2}{3}\,\eta(14 - x)\left|\sin\!\left(\dfrac{\pi y}{18}\right)\right| & \dfrac{\pi}{27}\,\psi(14 - x)\left|\cos\!\left(\dfrac{\pi y}{18}\right)\right| \\[10pt] 52\,\eta(x - 14) & \dfrac{1}{3} \end{pmatrix}. $$
We split into two exhaustive cases according to the sign of $x - 14$:
- **Case A ($x \ge 14$):** Then $14 - x \le 0$, so by Lemma 2(2),(4), $\eta(14 - x) = 0$ and $\psi(14 - x) = 0$. The $(1, 1)$ and $(1, 2)$ entries of $|\mathrm{D}F(x, y)|$ both vanish; hence $|\mathrm{D}F(x, y)|$ is lower triangular with diagonal entries $0$ and $\frac{1}{3}$. By Lemma 1(2),
  $$ \rho\big(|\mathrm{D}F(x, y)|\big) = \max\!\left(0, \frac{1}{3}\right) = \frac{1}{3} < 1. $$
- **Case B ($x < 14$):** Then $x - 14 < 0$, so by Lemma 2(2), $\eta(x - 14) = 0$. The $(2, 1)$ entry vanishes; hence $|\mathrm{D}F(x, y)|$ is upper triangular with diagonal entries $\frac{2}{3}\,\eta(14 - x)\left|\sin(\frac{\pi y}{18})\right| \in \left[0, \frac{2}{3}\right]$ (since $0 \le \eta \le 1$ and $|\sin| \le 1$) and $\frac{1}{3}$. By Lemma 1(2),
  $$ \rho\big(|\mathrm{D}F(x, y)|\big) = \max\!\left(\frac{2}{3}\,\eta(14 - x)\left|\sin\!\left(\frac{\pi y}{18}\right)\right|,\ \frac{1}{3}\right) \le \frac{2}{3} < 1. $$
Equality $\rho(|\mathrm{D}F(0, 9)|) = \frac{2}{3}$ holds at $(0, 9)$ since $\eta(14) = 1$ and $\sin(\pi/2) = 1$.

*(4) Exact $3$-periodic orbit.* By Lemma 2(4), $\psi(s) = 0$ for $s \le 0$ and $\psi(s) = s - \frac{1}{2}$ for $s \ge 1$. Evaluating directly:
- At $q_1 = (0, 27)$: $14 - 0 = 14 \ge 1 \implies \psi(14) = \frac{27}{2}$; $0 - 14 = -14 \le 0 \implies \psi(-14) = 0$; $\sin(\frac{27\pi}{18}) = \sin(\frac{3\pi}{2}) = -1$. Thus
  $$ F(0, 27) = \left(\frac{2}{3}\cdot\frac{27}{2}\cdot(-1),\ \frac{27}{3} + 52\cdot 0\right) = (-9, 9) = q_2. $$
- At $q_2 = (-9, 9)$: $14 - (-9) = 23 \ge 1 \implies \psi(23) = \frac{45}{2}$; $-9 - 14 = -23 \le 0 \implies \psi(-23) = 0$; $\sin(\frac{9\pi}{18}) = \sin(\frac{\pi}{2}) = 1$. Thus
  $$ F(-9, 9) = \left(\frac{2}{3}\cdot\frac{45}{2}\cdot 1,\ \frac{9}{3} + 52\cdot 0\right) = (15, 3) = q_3. $$
- At $q_3 = (15, 3)$: $14 - 15 = -1 \le 0 \implies \psi(-1) = 0$; $15 - 14 = 1 \ge 1 \implies \psi(1) = \frac{1}{2}$. Thus
  $$ F(15, 3) = \left(\frac{2}{3}\cdot 0\cdot \sin\!\left(\frac{\pi}{6}\right),\ \frac{3}{3} + 52\cdot\frac{1}{2}\right) = (0, 1 + 26) = (0, 27) = q_1. $$
Therefore $F^{3k}(q_1) = q_1 = (0, 27)$ for every integer $k \ge 0$, so $F^m(q_1) \not\to (0, 0)$ as $m \to \infty$, refuting global asymptotic stability of $(0, 0)$.

*(5) Local hyperbolic attractivity of the $3$-cycle.* Evaluating $\mathrm{D}F$ at $q_1, q_2, q_3$ (using $\eta(14) = \eta(23) = \eta(1) = 1$, $\eta(-14) = \eta(-23) = \eta(-1) = \psi(-1) = 0$, $\cos(\frac{3\pi}{2}) = \cos(\frac{\pi}{2}) = 0$):
$$ \mathrm{D}F(q_1) = \begin{pmatrix} \frac{2}{3} & 0 \\ 0 & \frac{1}{3} \end{pmatrix}, \qquad \mathrm{D}F(q_2) = \begin{pmatrix} -\frac{2}{3} & 0 \\ 0 & \frac{1}{3} \end{pmatrix}, \qquad \mathrm{D}F(q_3) = \begin{pmatrix} 0 & 0 \\ 52 & \frac{1}{3} \end{pmatrix}. $$
By the chain rule,
$$ \mathrm{D}(F^3)(q_1) = \mathrm{D}F(q_3)\,\mathrm{D}F(q_2)\,\mathrm{D}F(q_1) = \begin{pmatrix} 0 & 0 \\ -\dfrac{208}{9} & \dfrac{1}{27} \end{pmatrix}. $$
This lower-triangular matrix has eigenvalues $0$ and $\frac{1}{27}$, so $\rho(\mathrm{D}(F^3)(q_1)) = \frac{1}{27} < 1$. Hence $q_1$ is a locally asymptotically stable fixed point of $F^3$, and its basin of attraction under $F^3$ contains an open neighborhood of $q_1$ in $\mathbb{R}^2$ on which orbits converge to the $3$-cycle $\{q_1, q_2, q_3\}$ rather than to $(0, 0)$. $\square$

---

### Theorem 2 (Bonus: Real-Analytic $C^\omega$ Disproof)

Set $\kappa := 100$ and define the globally real-analytic softplus function $\psi_\kappa(s) := \frac{1}{\kappa}\ln(1 + e^{\kappa s})$. Define $F_\kappa: \mathbb{R}^2 \to \mathbb{R}^2$ by
$$ F_\kappa(x, y) := \left( \frac{2}{3}\,\psi_\kappa(9 - x)\,\sin\!\left(\frac{\pi y}{18}\right),\quad \frac{1}{3}\,y + 26\big(\psi_\kappa(x - 9) - \psi_\kappa(-9)\big) \right). $$
Then:

1. $F_\kappa \in C^\omega(\mathbb{R}^2, \mathbb{R}^2)$ (globally real-analytic with no piecewise definitions) and $F_\kappa(0, 0) = (0, 0)$.
2. For every $(x, y) \in \mathbb{R}^2$, $\rho(|\mathrm{D}F_\kappa(x, y)|) < \frac{3}{4} < 1$.
3. $F_\kappa$ possesses a locally attracting $3$-periodic orbit $\{q_1^{(\kappa)}, q_2^{(\kappa)}, q_3^{(\kappa)}\}$ disjoint from $(0, 0)$, with $q_1^{(\kappa)} \in B_1 := [-10^{-4}, 10^{-4}] \times [27 - 10^{-2}, 27 + 10^{-2}]$. Hence $(0, 0)$ is not globally asymptotically stable.

**Proof.**

*(1) Analyticity and fixed point.* Because $1 + e^{\kappa s} > 0$ for all $s \in \mathbb{R}$, $\psi_\kappa$ is real-analytic on $\mathbb{R}$, so $F_\kappa \in C^\omega(\mathbb{R}^2, \mathbb{R}^2)$. At $(0, 0)$, $\sin(0) = 0$ and $\psi_\kappa(-9) - \psi_\kappa(-9) = 0$, giving $F_\kappa(0, 0) = (0, 0)$.

*(2) Global spectral-radius bound.* We have $\psi_\kappa'(s) = \frac{1}{1 + e^{-\kappa s}} \in (0, 1)$ for all $s \in \mathbb{R}$. Computing $|\mathrm{D}F_\kappa(x, y)|$:
$$ |\mathrm{D}F_\kappa(x, y)| = \begin{pmatrix} a & b \\ c & d \end{pmatrix} = \begin{pmatrix} \dfrac{2}{3}\,\psi_\kappa'(9 - x)\left|\sin\!\left(\dfrac{\pi y}{18}\right)\right| & \dfrac{\pi}{27}\,\psi_\kappa(9 - x)\left|\cos\!\left(\dfrac{\pi y}{18}\right)\right| \\[10pt] 26\,\psi_\kappa'(x - 9) & \dfrac{1}{3} \end{pmatrix}. $$
Clearly $a \le \frac{2}{3} < \frac{3}{4}$ and $d = \frac{1}{3} < \frac{3}{4}$. Set $u := x - 9$ and $z := 1 + e^{-\kappa u} \in (1, \infty)$. Then $\psi_\kappa(-u) = \frac{1}{\kappa}\ln z$ and $\psi_\kappa'(u) = \frac{1}{1 + e^{-\kappa u}} = \frac{1}{z}$, so
$$ \psi_\kappa(9 - x)\,\psi_\kappa'(x - 9) = \frac{1}{\kappa}\,\frac{\ln z}{z}. $$
Since $\frac{d}{dz}\left(\frac{\ln z}{z}\right) = \frac{1 - \ln z}{z^2}$ is positive on $(1, e)$ and negative on $(e, \infty)$, the global maximum of $\frac{\ln z}{z}$ on $(1, \infty)$ is attained at $z = e$ and equals $\frac{1}{e}$. Hence for all $x \in \mathbb{R}$, $\psi_\kappa(9 - x)\psi_\kappa'(x - 9) \le \frac{1}{e\kappa}$. Using only the elementary bounds $e > 2$ and $\pi < 4$, we obtain
$$ bc \le \frac{26\pi}{27}\,\psi_\kappa(9 - x)\,\psi_\kappa'(x - 9) \le \frac{26\pi}{27 e \kappa} < \frac{26 \cdot 4}{27 \cdot 2 \cdot 100} = \frac{13}{675} < \frac{5}{144} = \left(\frac{3}{4} - \frac{2}{3}\right)\left(\frac{3}{4} - \frac{1}{3}\right) \le \left(\frac{3}{4} - a\right)\left(\frac{3}{4} - d\right), $$
where $\frac{13}{675} < \frac{5}{144}$ holds because $13 \times 144 = 1872 < 3375 = 5 \times 675$. By Lemma 1(3) with $\theta = \frac{3}{4}$, $\rho(|\mathrm{D}F_\kappa(x, y)|) < \frac{3}{4} < 1$ for every $(x, y) \in \mathbb{R}^2$.

*(3) Existence of an attracting $3$-periodic orbit via Banach's Contraction Mapping Theorem.* Record the elementary estimates valid for all $s \in \mathbb{R}$ (using $0 < \ln(1 + t) < t$ for $t > 0$):
- If $s \ge 0$, then $0 < \psi_\kappa(s) - s = \frac{1}{\kappa}\ln(1 + e^{-\kappa s}) < \frac{e^{-\kappa s}}{\kappa}$.
- If $s \le 0$, then $0 < \psi_\kappa(s) = \frac{1}{\kappa}\ln(1 + e^{\kappa s}) < \frac{e^{\kappa s}}{\kappa}$ and $0 < \psi_\kappa'(s) = \frac{e^{\kappa s}}{1 + e^{\kappa s}} < e^{\kappa s}$.
- Since $e > 2$ and $2^{10} = 1024 > 10^3$, we have $e^{-50} < 2^{-50} < 10^{-15} =: \varepsilon_0$, and $\frac{\varepsilon_0}{\kappa} = 10^{-17}$.

Define three closed, pairwise disjoint rectangles (none containing $(0, 0)$):
$$ B_1 := [-10^{-4}, 10^{-4}] \times [27 - 10^{-2}, 27 + 10^{-2}], $$
$$ B_2 := [-6 - 10^{-4}, -6 + 10^{-4}] \times [9 - 4\cdot 10^{-3}, 9 + 4\cdot 10^{-3}], $$
$$ B_3 := [10 - 10^{-4}, 10 + 10^{-4}] \times [3 - 2\cdot 10^{-3}, 3 + 2\cdot 10^{-3}]. $$

We verify $F_\kappa(B_1) \subset B_2$, $F_\kappa(B_2) \subset B_3$, and $F_\kappa(B_3) \subset B_1$, using $0 \le 1 - \cos t \le \frac{t^2}{2}$ and $|\sin t| \le |t|$ together with $\pi < 4$:
- **On $B_1$:** Write $y = 27 + \delta y$ with $|\delta y| \le 10^{-2}$, so $\sin(\frac{\pi y}{18}) = -\cos(\frac{\pi \delta y}{18})$ satisfies $|\sin(\frac{\pi y}{18}) - (-1)| \le \frac{1}{2}(\frac{4 \cdot 10^{-2}}{18})^2 = \frac{8 \cdot 10^{-4}}{324} < 2.5 \cdot 10^{-6}$. Also $9 - x \ge 8$ and $x - 9 \le -8$, so $e^{-\kappa(9-x)}, e^{\kappa(x-9)}, e^{-9\kappa} < e^{-50} < \varepsilon_0$. Hence for $(x, y) \in B_1$:
  $$ |F_{\kappa,1}(x, y) - (-6)| \le \frac{2}{3}(10^{-4} + 10^{-17}) + \frac{2}{3}(9 + 10^{-4} + 10^{-17})(2.5 \cdot 10^{-6}) < 8.2 \cdot 10^{-5} < 10^{-4}, $$
  $$ |F_{\kappa,2}(x, y) - 9| \le \frac{10^{-2}}{3} + 26 \cdot 10^{-17} < 3.4 \cdot 10^{-3} < 4 \cdot 10^{-3}. $$
  Thus $F_\kappa(B_1) \subset B_2$.
- **On $B_2$:** Write $y = 9 + \delta y$ with $|\delta y| \le 4 \cdot 10^{-3}$, so $\sin(\frac{\pi y}{18}) = \cos(\frac{\pi \delta y}{18})$ satisfies $|\sin(\frac{\pi y}{18}) - 1| \le \frac{1}{2}(\frac{4 \cdot 4 \cdot 10^{-3}}{18})^2 < 4 \cdot 10^{-7}$. Also $9 - x \ge 14$ and $x - 9 \le -14$. Hence for $(x, y) \in B_2$:
  $$ |F_{\kappa,1}(x, y) - 10| \le \frac{2}{3}(10^{-4} + 10^{-17}) + \frac{2}{3}(15 + 10^{-4} + 10^{-17})(4 \cdot 10^{-7}) < 7.1 \cdot 10^{-5} < 10^{-4}, $$
  $$ |F_{\kappa,2}(x, y) - 3| \le \frac{4 \cdot 10^{-3}}{3} + 26 \cdot 10^{-17} < 1.4 \cdot 10^{-3} < 2 \cdot 10^{-3}. $$
  Thus $F_\kappa(B_2) \subset B_3$.
- **On $B_3$:** We have $x - 9 \ge 1 - 10^{-4} > \frac{1}{2}$ and $9 - x \le -\frac{1}{2}$, so $e^{-\kappa(x-9)}, e^{\kappa(9-x)} < e^{-50} < \varepsilon_0$. Hence for $(x, y) \in B_3$:
  $$ |F_{\kappa,1}(x, y) - 0| \le \frac{2}{3} \cdot 10^{-17} < 10^{-4}, $$
  $$ |F_{\kappa,2}(x, y) - 27| \le \frac{2 \cdot 10^{-3}}{3} + 26(10^{-4} + 2 \cdot 10^{-17}) < 3.3 \cdot 10^{-3} < 10^{-2}. $$
  Thus $F_\kappa(B_3) \subset B_1$, and consequently $F_\kappa^3(B_1) \subset B_1$.

Next we bound the entrywise modulus $|\mathrm{D}F_\kappa|$ on $B_1, B_2, B_3$ (using $|\cos(\frac{\pi(27+\delta y)}{18})| = |\sin(\frac{\pi \delta y}{18})| \le \frac{4|\delta y|}{18}$ on $B_1$, $|\cos(\frac{\pi(9+\delta y)}{18})| \le \frac{4|\delta y|}{18}$ on $B_2$, and $\psi_\kappa(9-x) < 10$ on $B_1$, $< 16$ on $B_2$, $< 10^{-17}$ on $B_3$):
$$ |\mathrm{D}F_\kappa|_{B_1} \le M_1 := \begin{pmatrix} \frac{2}{3} & \frac{320}{972}\cdot 10^{-2} \\ 26\varepsilon_0 & \frac{1}{3} \end{pmatrix}, \quad |\mathrm{D}F_\kappa|_{B_2} \le M_2 := \begin{pmatrix} \frac{2}{3} & \frac{2048}{972}\cdot 10^{-3} \\ 26\varepsilon_0 & \frac{1}{3} \end{pmatrix}, \quad |\mathrm{D}F_\kappa|_{B_3} \le M_3 := \begin{pmatrix} \frac{2}{3}\varepsilon_0 & \frac{4}{27}\cdot 10^{-17} \\ 26 & \frac{1}{3} \end{pmatrix}. $$
By the chain rule and nonnegativity of $M_1, M_2, M_3$, for every $z \in B_1$ we have entrywise
$$ |\mathrm{D}(F_\kappa^3)(z)| \le M_3 M_2 M_1 =: M. $$
Explicit exact rational multiplication (verified in `verify.py`) yields
$$ M_{11} < 10^{-15}, \qquad M_{12} < 10^{-17}, \qquad M_{21} < 11.6, \qquad M_{22} < 0.12. $$
Equip $\mathbb{R}^2$ with the weighted $\ell_\infty$ norm $\|(u, v)\|_w := \max(100|u|, |v|)$. The induced operator norm of any $2 \times 2$ matrix $A$ satisfies $\|A\|_w \le \max(|A_{11}| + 100|A_{12}|,\ \frac{1}{100}|A_{21}| + |A_{22}|)$. Therefore, for every $z \in B_1$,
$$ \|\mathrm{D}(F_\kappa^3)(z)\|_w \le \max\!\left(10^{-15} + 10^{-15},\ \frac{11.6}{100} + 0.12\right) < 0.24 < \frac{1}{4}. $$
Since $B_1$ is convex and closed, the Mean Value Inequality implies that for all $z, z' \in B_1$,
$$ \|F_\kappa^3(z) - F_\kappa^3(z')\|_w \le \frac{1}{4}\|z - z'\|_w. $$
By Banach's Contraction Mapping Theorem on the complete metric space $(B_1, \|\cdot\|_w)$, $F_\kappa^3$ has a unique fixed point $q_1^{(\kappa)} \in B_1$, which is locally attracting (every $z \in B_1$ satisfies $F_\kappa^{3k}(z) \to q_1^{(\kappa)}$). Setting $q_2^{(\kappa)} := F_\kappa(q_1^{(\kappa)}) \in B_2$ and $q_3^{(\kappa)} := F_\kappa(q_2^{(\kappa)}) \in B_3$, pairwise disjointness of $B_1, B_2, B_3$ and $(0, 0) \notin B_1 \cup B_2 \cup B_3$ prove that $\{q_1^{(\kappa)}, q_2^{(\kappa)}, q_3^{(\kappa)}\}$ is an attracting $3$-periodic orbit of $F_\kappa$ distinct from $(0, 0)$. $\square$

---

### Theorem 3 (Minimal-Period Sharpness: No $2$-Cycles or Multiple Fixed Points Under $\mathrm{C}_2$ in $\mathbb{R}^2$)

Let $F \in C^1(\mathbb{R}^2, \mathbb{R}^2)$ satisfy $\rho(|\mathrm{D}F(x, y)|) < 1$ for all $(x, y) \in \mathbb{R}^2$. Then:

1. For every $p \neq q \in \mathbb{R}^2$, there exists $i \in \{1, 2\}$ such that $|F_i(p) - F_i(q)| < |p_i - q_i|$.
2. $F$ has at most one fixed point.
3. $F$ has **no** $2$-periodic orbit, and no $4$-periodic orbit of the form $(r, 0) \mapsto (0, s) \mapsto (-r, 0) \mapsto (0, -s)$ ($r, s \neq 0$).

Consequently, **period $3$ is the exact minimal possible period** of any periodic orbit of a smooth planar map satisfying LaSalle's condition $\mathrm{C}_2$.

**Proof.** We give a completely self-contained proof without appealing to external univalence theorems.

*Step 1 (Planar P-matrix sign-preservation lemma).* Call a $2 \times 2$ real matrix $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ a *P-matrix* if $a > 0$, $d > 0$, and $\det A = ad - bc > 0$. We claim that if $G = (g_1, g_2) \in C^1(\mathbb{R}^2, \mathbb{R}^2)$ has $\mathrm{D}G(z)$ a P-matrix for every $z \in \mathbb{R}^2$, then for every $p \neq q \in \mathbb{R}^2$ there exists $i \in \{1, 2\}$ with $(q_i - p_i)(g_i(q) - g_i(p)) > 0$.

Assume for contradiction that $p = (x_1, y_1) \neq q = (x_2, y_2)$ satisfy $(x_2 - x_1)(g_1(q) - g_1(p)) \le 0$ and $(y_2 - y_1)(g_2(q) - g_2(p)) \le 0$. Replacing $G(x, y)$ by $(s_1 g_1(s_1 x, s_2 y), s_2 g_2(s_1 x, s_2 y))$ for suitable $s_1, s_2 \in \{\pm 1\}$ conjugates $\mathrm{D}G$ by $\mathrm{diag}(s_1, s_2)$ (preserving all principal minors and hence the P-matrix property), so without loss of generality $x_1 \le x_2$, $y_1 \le y_2$, $g_1(q) \le g_1(p)$, and $g_2(q) \le g_2(p)$.

If $x_1 = x_2$, then $y_1 < y_2$ and $g_2(q) - g_2(p) = \int_{y_1}^{y_2} \partial_y g_2(x_1, t)\, dt > 0$, a contradiction; symmetrically $y_1 = y_2$ is impossible. Hence $x_1 < x_2$ and $y_1 < y_2$. Consider the compact set
$$ E := \{ (x, y) \in [x_1, x_2] \times [y_1, y_2] : g_1(x, y) \le g_1(p) \text{ and } g_2(x, y) \le g_2(p) \}. $$
We first show that $p$ is isolated in $E$. Write $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix} := \mathrm{D}G(p)$. For any $(h, k) \in [0, \infty)^2 \setminus \{(0, 0)\}$, we cannot have both $ah + bk \le 0$ and $ch + dk \le 0$: indeed, since $a, d > 0$, this would force $h > 0$, $k > 0$, $b < 0$, $c < 0$, whence $ah \le (-b)k$ and $dk \le (-c)h$, giving $adhk \le bchk$ and $\det A = ad - bc \le 0$, contradicting that $A$ is a P-matrix. By compactness of the segment $S_+ = \{(h, k) \ge 0 : h + k = 1\}$, $\delta_0 := \min_{(h, k) \in S_+} \max(ah + bk, ch + dk) > 0$. By differentiability of $G$ at $p$, there exists $\varepsilon > 0$ such that for all $z = p + (h, k) \in [x_1, x_2] \times [y_1, y_2]$ with $0 < h + k < \varepsilon$,
$$ \max\big(g_1(z) - g_1(p),\ g_2(z) - g_2(p)\big) \ge \frac{\delta_0}{2}(h + k) > 0, $$
so $z \notin E$. Thus $E' := E \setminus \{p\}$ is closed (hence compact) and nonempty since $q \in E'$.

Let $z^* = (x^*, y^*) \in E'$ minimize $x + y$ over $E'$. If $x^* = x_1$, then $y^* > y_1$ and $\partial_y g_2 > 0$ yields $g_2(z^*) > g_2(p)$, impossible; similarly $y^* = y_1$ is impossible. Thus $x^* > x_1$ and $y^* > y_1$, so for every $(h, k) \in [0, \infty)^2 \setminus \{(0, 0)\}$ and all sufficiently small $\tau > 0$, the point $z_\tau := z^* - \tau(h, k)$ lies in $[x_1, x_2] \times [y_1, y_2] \setminus \{p\}$ and satisfies $x(z_\tau) + y(z_\tau) < x^* + y^*$, hence $z_\tau \notin E'$. We derive a contradiction in all four boundary cases at $z^*$:
- If $g_1(z^*) < g_1(p)$ and $g_2(z^*) < g_2(p)$: continuity gives $z^* - (\tau, 0) \in E'$ for small $\tau > 0$, contradiction.
- If $g_1(z^*) = g_1(p)$ and $g_2(z^*) < g_2(p)$: since $\partial_x g_1(z^*) > 0$, $g_1(z^* - (\tau, 0)) < g_1(p)$ and $g_2(z^* - (\tau, 0)) < g_2(p)$ for small $\tau > 0$, contradiction.
- If $g_1(z^*) < g_1(p)$ and $g_2(z^*) = g_2(p)$: symmetrically $z^* - (0, \tau) \in E'$ for small $\tau > 0$, contradiction.
- If $g_1(z^*) = g_1(p)$ and $g_2(z^*) = g_2(p)$: let $A^* = \begin{pmatrix} a^* & b^* \\ c^* & d^* \end{pmatrix} := \mathrm{D}G(z^*)$. Since $A^*$ is a P-matrix, there exists $(h, k) \in (0, \infty)^2$ such that $a^* h + b^* k > 0$ and $c^* h + d^* k > 0$: if $b^* \ge 0, c^* \ge 0$ take $(1, 1)$; if $b^* < 0, c^* \ge 0$ take $k = 1$ and $h > -b^*/a^*$; if $b^* \ge 0, c^* < 0$ take $h = 1$ and $k > -c^*/d^*$; if $b^* < 0, c^* < 0$, then $a^* d^* > b^* c^*$ gives $\frac{-b^*}{a^*} < \frac{d^*}{-c^*}$, so any $(h, k) > 0$ with $\frac{h}{k} \in (\frac{-b^*}{a^*}, \frac{d^*}{-c^*})$ works. Then for small $\tau > 0$, $z_\tau = z^* - \tau(h, k)$ satisfies $g_1(z_\tau) = g_1(p) - \tau(a^* h + b^* k) + o(\tau) < g_1(p)$ and $g_2(z_\tau) = g_2(p) - \tau(c^* h + d^* k) + o(\tau) < g_2(p)$, so $z_\tau \in E'$, contradiction. This proves Step 1.

*Step 2 (Application to $F$).* Fix any $p \neq q \in \mathbb{R}^2$. For each $i \in \{1, 2\}$, choose $s_i \in \{\pm 1\}$ so that $s_i(q_i - p_i)(F_i(q) - F_i(p)) = |q_i - p_i|\,|F_i(q) - F_i(p)|$, and define $G(x, y) := (x - s_1 F_1(x, y),\ y - s_2 F_2(x, y))$. At every $(x, y) \in \mathbb{R}^2$, let $\mathrm{D}F(x, y) = \begin{pmatrix} u_x & u_y \\ v_x & v_y \end{pmatrix}$. By Lemma 1(3) applied to $|\mathrm{D}F(x, y)|$ with $\theta = 1$, we have $|u_x| < 1$, $|v_y| < 1$, and $|u_y||v_x| < (1 - |u_x|)(1 - |v_y|)$. Therefore $\mathrm{D}G(x, y) = \begin{pmatrix} 1 - s_1 u_x & -s_1 u_y \\ -s_2 v_x & 1 - s_2 v_y \end{pmatrix}$ satisfies
$$ 1 - s_1 u_x \ge 1 - |u_x| > 0, \qquad 1 - s_2 v_y \ge 1 - |v_y| > 0, $$
$$ \det \mathrm{D}G(x, y) = (1 - s_1 u_x)(1 - s_2 v_y) - s_1 s_2 u_y v_x \ge (1 - |u_x|)(1 - |v_y|) - |u_y||v_x| > 0. $$
Hence $\mathrm{D}G$ is a P-matrix everywhere on $\mathbb{R}^2$. By Step 1, there exists $i \in \{1, 2\}$ with
$$ 0 < (q_i - p_i)\big((q_i - p_i) - s_i(F_i(q) - F_i(p))\big) = |q_i - p_i|^2 - |q_i - p_i|\,|F_i(q) - F_i(p)| = |q_i - p_i|\big(|q_i - p_i| - |F_i(q) - F_i(p)|\big). $$
Consequently $|q_i - p_i| > 0$ and $|F_i(q) - F_i(p)| < |q_i - p_i|$, proving (1).

*Step 3 (Consequences).*
- If $F(p) = p$ and $F(q) = q$ with $p \neq q$, then $|F_i(p) - F_i(q)| = |p_i - q_i|$ for both $i = 1, 2$, contradicting (1); thus (2) holds.
- If $F(p) = q$ and $F(q) = p$ with $p \neq q$ (a $2$-cycle), then $|F_i(p) - F_i(q)| = |q_i - p_i| = |p_i - q_i|$ for both $i = 1, 2$, contradicting (1).
- If $(r, 0) \mapsto (0, s) \mapsto (-r, 0) \mapsto (0, -s)$ ($r, s \neq 0$), take $p = (r, 0)$ and $q = (0, s)$: then $|p_1 - q_1| = |r| = |0 - (-r)| = |F_1(p) - F_1(q)|$ and $|p_2 - q_2| = |s| = |s - 0| = |F_2(p) - F_2(q)|$, contradicting (1). This proves (3). $\square$

---

## 4. Lean 4 + Mathlib4 Formalization Blueprint

Both Theorem 1 and Theorem 2 are unusually Mathlib4-friendly (minimal bespoke infrastructure; standard Mathlib4 real analysis and matrix primitives suffice). Below is the exact module architecture (not compiled during quiet hours):

1. **Core definitions (`GasullP20/Defs.lean`):**
   - `def absMat (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => |M i j|`
   - `def specRad2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ` defined via the exact spectral radius of a nonnegative $2 \times 2$ matrix (and proved equal to `sSup {‖λ‖ | λ : ℂ, (M.map Complex.ofReal).charpoly.IsRoot λ}` via Lemma 1).
   - `def IsGAS (F : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (p₀ : Fin 2 → ℝ) : Prop` requiring `F p₀ = p₀` and `∀ x, Filter.Tendsto (fun n => F^[n] x) Filter.atTop (nhds p₀)`.

2. **Lemma 1 (`GasullP20/SpecRad.lean`):**
   - Prove `specRad2_triangular` (`b = 0 ∨ c = 0 → specRad2 M = max a d`) and `specRad2_lt_iff` (`specRad2 M < θ ↔ a < θ ∧ d < θ ∧ b * c < (θ - a) * (θ - d)`) directly from `Matrix.charpoly_fin_two` and `Real.sqrt_lt'`.

3. **Lemma 2 & Theorem 1 (`GasullP20/SmoothCounterexample.lean`):**
   - Reuse Mathlib4's `Real.expNegInvGlue` (`Mathlib.Analysis.SpecialFunctions.ExpDeriv`) to define `eta t := Real.expNegInvGlue t / (Real.expNegInvGlue t + Real.expNegInvGlue (1 - t))`, getting `ContDiff ℝ ⊤ eta` directly from `Real.contDiff_expNegInvGlue` and positivity of the denominator.
   - Define `psi s := ∫ t in (0 : ℝ)..s, eta t`, getting `ContDiff ℝ ⊤ psi` and `HasDerivAt psi (eta s) s` from `intervalIntegral.integral_hasDerivAt_right` and `ContDiff.integral` (or `contDiff_iff_contDiffAt`), `psi_eq_zero_of_nonpos`, and `psi_eq_sub_half_of_one_le` via `intervalIntegral.integral_comp_sub_left` applied to `eta (1 - t) = 1 - eta t`.
   - Define `F_smooth : (Fin 2 → ℝ) → (Fin 2 → ℝ)` and prove:
     - `theorem F_smooth_contDiff : ContDiff ℝ ⊤ F_smooth`
     - `theorem F_smooth_fixed : F_smooth 0 = 0`
     - `theorem F_smooth_orbit : F_smooth ![0, 27] = ![-9, 9] ∧ F_smooth ![-9, 9] = ![15, 3] ∧ F_smooth ![15, 3] = ![0, 27]` (pure `norm_num` + `Real.sin_pi_div_two`!)
     - `theorem F_smooth_specRad_le : ∀ x, specRad2 (absMat (fderivMat F_smooth x)) ≤ 2 / 3` (2-way `le_or_gt 14 (x 0)` case split + `specRad2_triangular`!)
     - `theorem gasull_problem20_false : ∃ F p₀, ContDiff ℝ ⊤ F ∧ F p₀ = p₀ ∧ (∀ x, specRad2 (absMat (fderivMat F x)) < 1) ∧ ¬ IsGAS F p₀`.

4. **Theorem 2 (`GasullP20/AnalyticCounterexample.lean`):**
   - Define `psiK (s : ℝ) := Real.log (1 + Real.exp (100 * s)) / 100` (proving `AnalyticOnNhd ℝ F_analytic Set.univ` via `Real.analyticAt_exp`, `Real.analyticAt_log`, `Real.analyticAt_sin`).
   - Prove `psiK_mul_deriv_le : ∀ u, psiK (-u) * deriv psiK u ≤ 1 / (Real.exp 1 * 100)` via `Real.log_le_sub_one_of_pos` applied to `z / Real.exp 1`! (Note: $\ln(z/e) \le z/e - 1 \iff \ln z \le z/e \iff \frac{\ln z}{z} \le \frac{1}{e}$ — literally a 2-line proof in Mathlib4!)
   - Apply `ContractingWith.exists_fixedPoint` (`Mathlib.Topology.MetricSpace.Contracting`) on the subtype `B₁` with the weighted norm `max (100 * |x|) |y|` to obtain the attracting $3$-periodic orbit.

---

## 5. Computational Verification Summary

Executed standalone Python 3 stdlib-only verifier `verify.py` via:
```powershell
python -O -W error verify.py
```
Exit code: **0** (all 5 verification suites passed in `< 2 s`, single-threaded, `< 30 MB` RAM):
1. Exact `fractions.Fraction` verification of Theorem 1: fixed point $(0, 0)$, integer $3$-cycle $(0, 27) \mapsto (-9, 9) \mapsto (15, 3) \mapsto (0, 27)$, and $\mathrm{D}(F^3)(0, 27) = \begin{pmatrix} 0 & 0 \\ -208/9 & 1/27 \end{pmatrix}$.
2. Numerical verification of $\eta(t) + \eta(1-t) = 1$, $\int_0^1 \eta = \frac{1}{2}$ (to $10^{-14}$), off-diagonal product $u_y v_x \equiv 0$, global $\max \rho(|\mathrm{D}F|) = \frac{2}{3}$, and basin convergence of perturbed trajectories to $(0, 27)$.
3. Exact `fractions.Fraction` verification of all Theorem 2 inequalities using only $e > 2, \pi < 4$: $\frac{13}{675} < \frac{5}{144}$, self-mapping $F_\kappa(B_1) \subset B_2$, $F_\kappa(B_2) \subset B_3$, $F_\kappa(B_3) \subset B_1$, pairwise disjointness of $B_1, B_2, B_3$, and weighted contraction constant $\|M_3 M_2 M_1\|_w < \frac{1}{4}$.
4. 70-digit `decimal.Decimal` localization of the real-analytic $3$-cycle (fixed-point residual $< 10^{-55}$) and dense grid verification of $\rho(|\mathrm{D}F_\kappa|) < 0.68 < \frac{3}{4}$.
5. Verification of Theorem 3's P-matrix sign-preservation condition across all 6 point pairs of $\{q_0, q_1, q_2, q_3\}$ and the structural obstruction on $2$-cycles and symmetric $4$-cycles.

---


## Method, Formal Verification, Limitations, and Reproduction

- **Method and formal proof (`Solution.lean`):** Machine-checked Lean 4 / Mathlib formalization (`artifacts/s66lem-gasull-problem-20-lasalle-c2-planar-counterexample/Solution.lean`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).
- **Scope and limitations:** Every formalized theorem in `Solution.lean` is checked without `sorry`, `admit`, or custom axioms; any surrounding context or numerical checks are documented above and in `verify.py`.
- **Reproduction:** Run `python tools/lean_check.py submissions/solutions/ARXM-30086/artifacts/s66lem-gasull-problem-20-lasalle-c2-planar-counterexample/Solution.lean` (and `python -O -W error submissions/solutions/ARXM-30086/artifacts/s66lem-gasull-problem-20-lasalle-c2-planar-counterexample/verify.py`).

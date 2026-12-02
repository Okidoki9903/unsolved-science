# Resolution of Problem 12 in `FORM-20023`: Exact Regularity Threshold $\alpha_m$ for Uniformly Positive Quadratic Stochastic Operators for All $m \ge 3$

## 1. Target Problem, Verbatim Statement, and Primary Sources

- **Catalog ID:** `FORM-20023` (`unsolvedscience.org`, subfield: *Mathematics $\to$ Dynamical Systems*; umbrella catalog entry for the 2011 survey — preprint companion `ARXM-30051`; this submission specifically resolves **Problem 12**).
- **Primary Published Source:** R. Ganikhodjaev, F. Mukhamedov, and U. Rozikov, *Quadratic Stochastic Operators and Processes: Results and Open Problems*, Infinite Dimensional Analysis, Quantum Probability and Related Topics **14**(2) (2011), 279–335, DOI [`10.1142/S0219025711004365`](https://doi.org/10.1142/S0219025711004365) (Section 2.9, Regularity of QSO).
- **Direct Open-Access Preprint Source (verified verbatim from arXiv TeX):** R. N. Ganikhodzhaev and U. A. Rozikov, *Quadratic Stochastic Operators: Results and Open Problems*, [`arXiv:0902.4207v2`](https://arxiv.org/abs/0902.4207), Section "Regularity of QSO", Theorem 7 and Problem 12.
- **Original Formulation:** R. N. Ganikhodzhaev and A. T. Sarymsakov, *A simple criterion for regularity of quadratic stochastic operators*, Dokl. Akad. Nauk UzSSR, no. 11 (1988), 5–6 (Russian).

### Setup and Verbatim Problem Statement (`arXiv:0902.4207v2`, Section "Regularity of QSO")

A quadratic stochastic operator (QSO) on the $(m-1)$-dimensional probability simplex
$$S^{m-1} = \left\{ x = (x_1, \dots, x_m) \in \mathbb{R}^m : x_i \ge 0,\; \sum_{i=1}^m x_i = 1 \right\}$$
is a mapping $V: S^{m-1} \to S^{m-1}$ of the form
$$(V(x))_k = \sum_{i,j=1}^m P_{ij,k} x_i x_j, \qquad k = 1, \dots, m,$$
where the coefficients of heredity $P = (P_{ij,k})_{i,j,k=1}^m$ satisfy
$$P_{ij,k} \ge 0, \qquad P_{ij,k} = P_{ji,k}, \qquad \sum_{k=1}^m P_{ij,k} = 1 \qquad (i,j,k = 1, \dots, m).$$
Following the standard definition (used in the 2011 IDAQP survey and Shmalo 2026; note that `arXiv:0902.4207v2` defines $\omega$-limit sets but omits an explicit definition of "regular"), a QSO $V$ is called **regular** if for every initial point $x^{(0)} \in S^{m-1}$, the trajectory $x^{(n)} = V^n(x^{(0)})$ converges as $n \to \infty$ (i.e., $\lim_{n \to \infty} V^n(x^{(0)})$ exists).

> **Section "Regularity of QSO" (`arXiv:0902.4207v2`, verbatim):**
> "In [17] the authors consider an arbitrary QSO $V: S^{m-1} \to S^{m-1}$ with matrix $\mathbf{P} = (P_{ij,k})$ and studied the problem of finding the smallest $\alpha_m$ such that the condition $P_{ij,k} > \alpha_m$ implies the regularity of $V$.
>
> **Theorem 7.** [17] 1) *If $P_{ij,k} > \frac{1}{2m}$ then $V$ is regular.*
> 2) *$\alpha_2 = \frac{1}{2}(3 - \sqrt{7})$.*
>
> **Problem 12.** *Find exact values of $\alpha_m$ for any $m \ge 3$.*"

*(Remark on $m=2$: Under eqs. (4)–(5) of `arXiv:0902.4207v2` with $P_{ij,k} > \alpha$, the value $\alpha_2 = \frac{1}{2}(3 - \sqrt{7})$ stated in Theorem 7(2) is erroneous by a factor of $2$; as proved by Shmalo (Nov 2026, `10.5281/zenodo.24237325`) and re-proved self-containedly in Theorem 2 below, the exact threshold is $\alpha_2 = \frac{3 - \sqrt{7}}{4}$, and $\frac{1}{2}(3 - \sqrt{7}) = 2\alpha_2$ is consistent with the threshold on the uniform-mixture weight $\gamma = m\alpha = 1 - \lambda$.)*

---

## 2. Main Results

**Theorem 1 (Resolution of Problem 12 for All $m \ge 3$).**
*For every integer $m \ge 3$, the exact regularity threshold $\alpha_m$ is*
$$\alpha_m = \frac{1}{2m}\left(1 - \frac{1}{\sqrt{m+1}}\right).$$
*Equivalently, writing $\lambda_m^* := 1 - m\alpha_m = \frac{1}{2}\left(1 + \frac{1}{\sqrt{m+1}}\right)$:*
1. *(Uniform Banach Contraction Above Threshold)* For every $\alpha \in (\alpha_m, \frac{1}{m})$ and every QSO $V: S^{m-1} \to S^{m-1}$ satisfying $P_{ij,k} \ge \alpha$ for all $i,j,k \in \{1,\dots,m\}$, there exist an explicit parameter $s \in (0, \frac{1}{2})$ and an explicit constant $q(\alpha, m) \in (0, 1)$ (depending only on $\alpha$ and $m$, independent of $P$) such that $V$ maps $S^{m-1}$ into the compact interior simplex $S_\alpha^{m-1} := \{x \in S^{m-1} : x_k \ge \alpha \text{ for all } k\}$ and is a strict Banach contraction on $S_\alpha^{m-1}$ with respect to the hybrid $\ell_1$–Thompson metric
   $$\Phi_s(u, v) := \max\!\left(\|u - v\|_1,\; 4s \max_{1 \le k \le m} \frac{|u_k - v_k|}{u_k + v_k}\right),$$
   satisfying $\Phi_s(V(u), V(v)) \le q(\alpha, m)\,\Phi_s(u, v)$ for all $u, v \in S_\alpha^{m-1}$. Consequently, $V$ has a unique fixed point $x^* \in S_\alpha^{m-1}$ and every trajectory converges geometrically to $x^*$.
2. *(Closed-Threshold Regularity at $\alpha = \alpha_m$)* Even at the exact critical threshold $\alpha = \alpha_m$, if $P_{ij,k} \ge \alpha_m$ for all $i,j,k \in \{1,\dots,m\}$, then $V$ is non-expansive and $V^2$ is strictly contractive ($\Phi_{s_m}(V^2(u), V^2(v)) < \Phi_{s_m}(u, v)$ for all $u \ne v$ in $S_{\alpha_m}^{m-1}$) with $s_m = \frac{1}{\sqrt{m+1}+1}$. Hence $V$ is regular, with a unique globally attracting fixed point $x^* \in S_{\alpha_m}^{m-1}$.
3. *(Sharp Necessity for All $\alpha < \alpha_m$; following Shmalo 2026)* For every $\alpha \in (0, \alpha_m)$, the explicit QSO family $V^{(m,\alpha)}: S^{m-1} \to S^{m-1}$ (constructed in Shmalo, `10.5281/zenodo.24237325`, Nov 2026) with $\min_{i,j,k} P_{ij,k} = \alpha$ possessing an explicit non-trivial period-2 orbit $u \ne v$ in $S_\alpha^{m-1}$ ($V^{(m,\alpha)}(u) = v$, $V^{(m,\alpha)}(v) = u$), so $V^{(m,\alpha)}$ is not regular (under either the weaker orbit-convergence definition or the stronger unique-global-attractor definition). In particular, for any $\alpha_0 < \alpha_m$, choosing $\alpha \in (\alpha_0, \alpha_m)$ yields a non-regular QSO satisfying the strict inequality $P_{ij,k} > \alpha_0$ for all $i,j,k$.

**Theorem 2 (Exact $m = 2$ Threshold, Shmalo 2026, Self-Contained Proof & Factor-of-2 Note).**
*For $m = 2$, the exact regularity threshold is*
$$\alpha_2 = \frac{3 - \sqrt{7}}{4} \approx 0.0885621722.$$
*Every QSO on $S^1$ with $P_{ij,k} \ge \alpha_2$ is regular (with a unique globally attracting fixed point), whereas for every $\alpha \in (0, \alpha_2)$ the QSO $V(t, 1-t)_1 = \alpha + (1 - 2\alpha)(1-t)^2$ satisfies $\min_{i,j,k} P_{ij,k} = \alpha$ and admits an explicit non-trivial period-2 orbit in $(\alpha, 1-\alpha)$. Thus the figure $\frac{1}{2}(3 - \sqrt{7})$ quoted in Theorem 7(2) of `arXiv:0902.4207v2` is erroneous under its own eqs. (4)–(5); it equals $2\alpha_2 = m\alpha_2$, consistent with the threshold on the uniform-mixture weight $\gamma = 2\alpha = 1 - \lambda$.*

### Comparison with Prior Bounds

| $m$ | Exact $\alpha_m$ (Theorem 1) | Shmalo (Nov 2026) Fisher–Rao upper bound | Ganikhodzhaev–Sarymsakov (1988) $\frac{1}{2m}$ | Upper-bound gap closed |
|---:|---:|---:|---:|---:|
| 3 | $\frac{1}{12} \approx 0.083333333$ | $\frac{1}{9} \approx 0.111111111$ | $0.166666667$ | $0.027777778$ |
| 4 | $\frac{1}{8}\left(1 - \frac{1}{\sqrt{5}}\right) \approx 0.069098301$ | $\frac{2}{14+\sqrt{68}} \approx 0.089902949$ | $0.125000000$ | $0.020804649$ |
| 5 | $\frac{1}{10}\left(1 - \frac{1}{\sqrt{6}}\right) \approx 0.059175171$ | $\frac{2}{17+\sqrt{89}} \approx 0.075660189$ | $0.100000000$ | $0.016485018$ |
| 10 | $\frac{1}{20}\left(1 - \frac{1}{\sqrt{11}}\right) \approx 0.034924433$ | $\frac{2}{32+\sqrt{224}} \approx 0.042583426$ | $0.050000000$ | $0.007658993$ |
| 100 | $\frac{1}{200}\left(1 - \frac{1}{\sqrt{101}}\right) \approx 0.004502481$ | $\frac{2}{302+\sqrt{11204}} \approx 0.004903776$ | $0.005000000$ | $0.000401295$ |

As $m \to \infty$, $\alpha_m = \frac{1}{2m} - \frac{1}{2m^{3/2}} + O(m^{-2})$, whereas Shmalo's Fisher–Rao upper bound $\frac{2}{3m+2+\sqrt{m^2+12m+4}} = \frac{1}{2m} - \frac{1}{m^2} + O(m^{-3})$ differs from $\alpha_m$ already at the second-order term $\Theta(m^{-3/2})$.

---

## 3. Complete Self-Contained Proof of Theorem 1

### 3.1. Barycentric Decomposition and Invariant Interior Simplex

**Lemma 1 (Barycentric Decomposition).**
*Let $m \ge 2$, $\alpha \in (0, \frac{1}{m})$, and $\lambda := 1 - m\alpha \in (0, 1)$. A QSO $V: S^{m-1} \to S^{m-1}$ satisfies $P_{ij,k} \ge \alpha$ for all $i,j,k \in \{1,\dots,m\}$ if and only if*
$$V(x) = \alpha \mathbf{1} + \lambda \widetilde{V}(x), \qquad \mathbf{1} = (1, \dots, 1) \in \mathbb{R}^m,$$
*for a QSO $\widetilde{V}: S^{m-1} \to S^{m-1}$ with coefficients $\widetilde{P}_{ij,k} = (P_{ij,k} - \alpha)/\lambda$. In particular, $V(S^{m-1}) \subset S_\alpha^{m-1} := \{x \in S^{m-1} : x_k \ge \alpha \text{ for all } k = 1, \dots, m\}$, and every coordinate of $x \in S_\alpha^{m-1}$ satisfies $\alpha \le x_k \le 1 - (m-1)\alpha$.*

*Proof.* Since $P_{ij,k} \ge \alpha$ and $\lambda = 1 - m\alpha > 0$, we have $\widetilde{P}_{ij,k} \ge 0$, $\widetilde{P}_{ij,k} = \widetilde{P}_{ji,k}$, and $\sum_{k=1}^m \widetilde{P}_{ij,k} = (1 - m\alpha)/\lambda = 1$. For any $x \in S^{m-1}$, $\sum_{i,j=1}^m x_i x_j = (\sum_{i=1}^m x_i)^2 = 1$, so $(V(x))_k = \alpha + \lambda (\widetilde{V}(x))_k \ge \alpha$. Moreover, $x_k = 1 - \sum_{j \ne k} x_j \le 1 - (m-1)\alpha$ for all $x \in S_\alpha^{m-1}$. (If $\alpha = \frac{1}{m}$, then $P_{ij,k} = \frac{1}{m}$ for all $i,j,k$ and $V$ is constant, hence trivially regular; no QSO exists with $\alpha > \frac{1}{m}$.) $\square$

*(Remark: Symmetry $P_{ij,k} = P_{ji,k}$ is part of the definition of a QSO; even if omitted, symmetrizing $P_{ij,k} \mapsto \frac{1}{2}(P_{ij,k} + P_{ji,k})$ leaves $V$ unchanged and preserves $P_{ij,k} \ge \alpha$.)*

### 3.2. The Hybrid $\ell_1$–Thompson Metric $\Phi_s$

For $u, v \in S_\alpha^{m-1}$ and any parameter $s > 0$, define
$$\ell(u, v) := \|u - v\|_1 = \sum_{k=1}^m |u_k - v_k|, \qquad \tau(u, v) := \max_{1 \le k \le m} \frac{|u_k - v_k|}{u_k + v_k},$$
$$\Phi_s(u, v) := \max\!\big(\ell(u, v),\; 4s\,\tau(u, v)\big).$$

**Lemma 2 (Metric Space Structure).**
*For every $\alpha \in (0, \frac{1}{m})$ and $s > 0$, both $\tau$ and $\Phi_s$ are metrics on $S_\alpha^{m-1}$ inducing the standard Euclidean topology. Consequently, $(S_\alpha^{m-1}, \Phi_s)$ is a compact, complete metric space.*

*Proof.* On $S_\alpha^{m-1}$, $u_k + v_k \ge 2\alpha > 0$, so $\tau(u, v)$ is well-defined, symmetric, non-negative, continuous, and vanishes if and only if $u = v$. For any $a, b > 0$,
$$\frac{|a - b|}{a + b} = \frac{|e^{\log(a/b)} - 1|}{e^{\log(a/b)} + 1} = \tanh\!\left(\frac{1}{2}\left|\log\frac{a}{b}\right|\right).$$
For any $t_1, t_2 \ge 0$, $\tanh(t_1 + t_2) = \frac{\tanh t_1 + \tanh t_2}{1 + \tanh t_1 \tanh t_2} \le \tanh t_1 + \tanh t_2$. Since $\tanh$ is increasing on $[0, \infty)$, for any $a, b, c > 0$:
$$\frac{|a - c|}{a + c} = \tanh\!\left(\frac{1}{2}\left|\log\frac{a}{c}\right|\right) \le \tanh\!\left(\frac{1}{2}\left|\log\frac{a}{b}\right| + \frac{1}{2}\left|\log\frac{b}{c}\right|\right) \le \frac{|a - b|}{a + b} + \frac{|b - c|}{b + c}.$$
Taking the maximum over $k = 1, \dots, m$ yields the triangle inequality for $\tau$. Since $\ell$ is a metric and $4s > 0$, $\Phi_s = \max(\ell, 4s\tau)$ is a metric. On $S_\alpha^{m-1}$, $\frac{1}{2}|u_k - v_k| \le \frac{|u_k - v_k|}{u_k + v_k} \le \frac{1}{2\alpha}|u_k - v_k|$, so $\Phi_s$ is bi-Lipschitz equivalent to $\|\cdot\|_1$ and induces the Euclidean topology. $\square$

### 3.3. The Two Master Contraction Estimates

Fix $u, v \in S_\alpha^{m-1}$ with $u \ne v$ and a parameter $s \in (0, \frac{1}{2}]$. Introduce the midpoint and gauge quantities:
$$z := \frac{u + v}{2} \in S_\alpha^{m-1}, \qquad \Phi := \Phi_s(u, v) > 0, \qquad \beta := \frac{\Phi}{4s} = \max\!\left(\frac{\ell(u, v)}{4s},\; \tau(u, v)\right) > 0,$$
and the normalized coordinate weights
$$w_i := \frac{u_i - v_i}{\beta(u_i + v_i)} = \frac{u_i - v_i}{2\beta z_i}, \qquad i = 1, \dots, m.$$
Observe the immediate identities:
1. $|w_i| \le \frac{\tau(u, v)}{\beta} \le 1$ for all $i = 1, \dots, m$.
2. $u_i = z_i(1 + \beta w_i)$ and $v_i = z_i(1 - \beta w_i)$ for all $i = 1, \dots, m$, whence
   $$u_i u_j - v_i v_j = 2\beta z_i z_j (w_i + w_j), \qquad u_i u_j + v_i v_j = 2 z_i z_j (1 + \beta^2 w_i w_j).$$
3. Partition $\{1, \dots, m\}$ into $I^+ := \{i : w_i > 0\}$, $I^- := \{j : w_j < 0\}$, and $I^0 := \{r : w_r = 0\}$. Since $u \ne v$ and $\sum_{i=1}^m (u_i - v_i) = 0$, both $I^+$ and $I^-$ are non-empty, and
   $$\widetilde{S} := \sum_{i \in I^+} z_i w_i = \frac{1}{2\beta}\sum_{i \in I^+} (u_i - v_i) = \frac{\ell(u, v)}{4\beta} = \frac{\ell(u, v)}{\Phi} s \in (0, s],$$
   and symmetrically $\sum_{j \in I^-} z_j(-w_j) = \widetilde{S}$, so $\sum_{i=1}^m z_i |w_i| = 2\widetilde{S}$.
4. Setting $A_{ijk} := \lambda \widetilde{P}_{ij,k} z_i z_j \ge 0$, we have $\sum_{k=1}^m A_{ijk} = \lambda z_i z_j$ and, for every $k = 1, \dots, m$,
   $$V(u)_k - V(v)_k = 2\beta \sum_{i,j=1}^m A_{ijk}(w_i + w_j), \qquad V(u)_k + V(v)_k = 2\alpha + 2\sum_{i,j=1}^m A_{ijk}(1 + \beta^2 w_i w_j). \tag{1}$$

**Lemma 3 (Master $\ell_1$ Estimate).**
*For every $u \ne v$ in $S_\alpha^{m-1}$ and every $s \in (0, \frac{1}{2}]$,*
$$\ell(V(u), V(v)) \le 8\beta\lambda\,\widetilde{S}(1 - \widetilde{S}) \le 2\lambda(1 - s)\,\Phi_s(u, v). \tag{2}$$
*Moreover, if $\tau(u, v) < \beta$ strictly, then the first inequality in $(2)$ is strict.*

*Proof.* Taking absolute values in the first identity of $(1)$, summing over $k = 1, \dots, m$, and using $\sum_{k=1}^m A_{ijk} = \lambda z_i z_j$, we obtain
$$\ell(V(u), V(v)) \le 2\beta\lambda \sum_{i,j=1}^m z_i z_j |w_i + w_j|.$$
For any two real numbers $a, b$, $|a + b| = |a| + |b|$ if $ab \ge 0$, and $|a + b| = |a| + |b| - 2\min(|a|, |b|)$ if $ab < 0$. Splitting the index set $\{1,\dots,m\}^2$ by signs of $w_i w_j$ and using $\sum_{i=1}^m z_i = 1$ gives
$$\sum_{i,j=1}^m z_i z_j |w_i + w_j| = 2\sum_{i=1}^m z_i |w_i| - 4\sum_{i \in I^+}\sum_{j \in I^-} z_i z_j \min(w_i, -w_j) = 4\widetilde{S} - 4\sum_{i \in I^+}\sum_{j \in I^-} z_i z_j \min(w_i, -w_j).$$
Since $0 < w_i \le 1$ for $i \in I^+$ and $0 < -w_j \le 1$ for $j \in I^-$, we have $\min(w_i, -w_j) \ge w_i(-w_j)$, with **strict** inequality whenever $\tau(u, v) < \beta$ (because then $\max_r |w_r| \le \tau(u,v)/\beta < 1$, and $z_i, z_j \ge \alpha > 0$ with $I^+, I^- \ne \emptyset$). Summing over $(i, j) \in I^+ \times I^-$ yields
$$\sum_{i \in I^+}\sum_{j \in I^-} z_i z_j \min(w_i, -w_j) \ge \left(\sum_{i \in I^+} z_i w_i\right)\left(\sum_{j \in I^-} z_j(-w_j)\right) = \widetilde{S}^2,$$
with strict inequality whenever $\tau(u, v) < \beta$. Therefore,
$$\ell(V(u), V(v)) \le 2\beta\lambda(4\widetilde{S} - 4\widetilde{S}^2) = 8\beta\lambda\,\widetilde{S}(1 - \widetilde{S}).$$
Finally, $0 < \widetilde{S} \le s \le \frac{1}{2}$ and the function $t \mapsto t(1 - t)$ is strictly increasing on $[0, \frac{1}{2}]$, so $\widetilde{S}(1 - \widetilde{S}) \le s(1 - s)$, giving $8\beta\lambda\,\widetilde{S}(1 - \widetilde{S}) \le 8\beta\lambda s(1 - s) = 2\lambda(1 - s)(4s\beta) = 2\lambda(1 - s)\Phi_s(u, v)$. $\square$

**Lemma 4 (Four-Quadrant Inequality and Master Thompson-Gauge Estimate).**
*For all $a, b \in [-1, 1]$ and $\beta \in (0, 1)$, letting $a_+ := \max(a, 0)$ and $b_+ := \max(b, 0)$,*
$$a + b - 1 - \beta^2 ab \le (1 - \beta^2)\, a_+ b_+. \tag{3}$$
*Consequently, for every $u \ne v$ in $S_\alpha^{m-1}$ and every $s > 0$ satisfying $\lambda s^2 \le \alpha$:*
- *If $0 < \beta < 1$, then for every $k \in \{1, \dots, m\}$,*
  $$|V(u)_k - V(v)_k| \le \beta\big(V(u)_k + V(v)_k\big) - 2\beta\big(\alpha - (1 - \beta^2)\lambda s^2\big), \tag{4}$$
  *and in particular $4s\,\tau(V(u), V(v)) < \Phi_s(u, v)$ strictly.*
- *If $\beta \ge 1$, then $\tau(V(u), V(v)) \le \frac{\lambda}{\lambda + 2\alpha} < 1 \le \beta$, and hence $4s\,\tau(V(u), V(v)) \le \frac{\lambda}{\lambda + 2\alpha}\,\Phi_s(u, v) < \Phi_s(u, v)$ strictly.*

*Proof.* We verify $(3)$ across the four sign quadrants of $(a, b) \in [-1, 1]^2$:
- $a \ge 0, b \ge 0$: $(a + b - 1 - \beta^2 ab) - (1 - \beta^2)ab = a + b - 1 - ab = -(1 - a)(1 - b) \le 0$.
- $a \ge 0, b \le 0$: set $c = -b \in [0, 1]$; then $a_+ b_+ = 0$ and $a - c - 1 + \beta^2 ac = -(1 - a) - c(1 - \beta^2 a) \le 0$ since $a \le 1$ and $\beta^2 a < 1$.
- $a \le 0, b \ge 0$: symmetric to the previous case.
- $a \le 0, b \le 0$: set $c = -a, d = -b \in [0, 1]$; then $a_+ b_+ = 0$ and $-c - d - 1 - \beta^2 cd \le -1 < 0$.

Now let $u \ne v$ in $S_\alpha^{m-1}$ with $\lambda s^2 \le \alpha$.
If $\beta \ge 1$, then by Lemma 1 every coordinate of $V(u)$ and $V(v)$ lies in $[L, U] = [\alpha, 1 - (m-1)\alpha]$, so for every $k$,
$$\frac{|V(u)_k - V(v)_k|}{V(u)_k + V(v)_k} \le \frac{U - L}{U + L} = \frac{1 - m\alpha}{1 - (m-2)\alpha} = \frac{\lambda}{\lambda + 2\alpha} < 1 \le \beta,$$
yielding $4s\,\tau(V(u), V(v)) \le \frac{\lambda}{\lambda + 2\alpha}(4s\beta) = \frac{\lambda}{\lambda + 2\alpha}\Phi_s(u, v) < \Phi_s(u, v)$.

If $0 < \beta < 1$, then using $(1)$ and applying $(3)$ to $(a, b) = (w_i, w_j) \in [-1, 1]^2$ together with $A_{ijk} \le \lambda z_i z_j$:
$$\begin{aligned}
\frac{1}{2\beta}\Big(\big(V(u)_k - V(v)_k\big) - \beta\big(V(u)_k + V(v)_k\big)\Big)
&= -\alpha + \sum_{i,j=1}^m A_{ijk}\big(w_i + w_j - 1 - \beta^2 w_i w_j\big) \\
&\le -\alpha + (1 - \beta^2)\sum_{i,j \in I^+} A_{ijk} w_i w_j \\
&\le -\alpha + (1 - \beta^2)\lambda \sum_{i,j \in I^+} z_i z_j w_i w_j \\
&= -\alpha + (1 - \beta^2)\lambda \widetilde{S}^2 \le -\alpha + (1 - \beta^2)\lambda s^2.
\end{aligned}$$
Swapping $u$ and $v$ negates $w$, swaps $I^+$ with $I^-$, and preserves $\widetilde{S}$, giving the identical upper bound for $\frac{1}{2\beta}((V(v)_k - V(u)_k) - \beta(V(u)_k + V(v)_k))$. Combining both signs gives $(4)$. Since $\lambda s^2 \le \alpha$ and $\beta > 0$, we have $\alpha - (1 - \beta^2)\lambda s^2 \ge \beta^2 \alpha > 0$, so $|V(u)_k - V(v)_k| < \beta(V(u)_k + V(v)_k)$ for all $k$, hence $\tau(V(u), V(v)) < \beta$ and $4s\,\tau(V(u), V(v)) < 4s\beta = \Phi_s(u, v)$. $\square$

### 3.4. Proof of Theorem 1, Parts 1 and 2 (Sufficiency for All $\alpha \ge \alpha_m$)

Let $m \ge 3$ and $\alpha_m = \frac{1}{2m}(1 - \frac{1}{\sqrt{m+1}})$, $\lambda_m^* = 1 - m\alpha_m = \frac{1}{2}(1 + \frac{1}{\sqrt{m+1}})$. Note that the quadratic $Q(\lambda) := 4(m+1)\lambda^2 - 4(m+1)\lambda + m$ has roots $\frac{1}{2}(1 \pm \frac{1}{\sqrt{m+1}})$, so for $\lambda \in (\frac{1}{2}, 1)$:
$$Q(\lambda) \le 0 \iff m(2\lambda - 1)^2 \le 4\lambda(1 - \lambda) \iff 1 - \frac{1}{2\lambda} \le \sqrt{\frac{1-\lambda}{m\lambda}} = \sqrt{\frac{\alpha}{\lambda}},$$
with strict inequality whenever $\lambda < \lambda_m^*$ (equivalently $\alpha > \alpha_m$).

**Proof of Part 1 ($\alpha \in (\alpha_m, \frac{1}{m})$).**
Let $\lambda = 1 - m\alpha \in (0, \lambda_m^*)$, and set $s_{\max} := \min(\sqrt{\alpha/\lambda}, \frac{1}{2})$. Choose
$$s := \begin{cases} \frac{1}{2} s_{\max} & \text{if } \lambda \le \frac{1}{2}, \\[4pt] \frac{1}{2}\!\left(\left(1 - \frac{1}{2\lambda}\right) + s_{\max}\right) & \text{if } \lambda \in (\frac{1}{2}, \lambda_m^*). \end{cases}$$
In both cases, $0 < s < \min(\sqrt{\alpha/\lambda}, \frac{1}{2})$ (for $\lambda \in (\frac{1}{2}, \lambda_m^*)$, both $1 - \frac{1}{2\lambda} < \frac{1}{2}$ and $1 - \frac{1}{2\lambda} < \sqrt{\alpha/\lambda}$ hold strictly), hence:
- $q_1 := 2\lambda(1 - s) < 1$;
- $\delta := \alpha - \lambda s^2 > 0$.

For any $u \ne v$ in $S_\alpha^{m-1}$, Lemma 3 gives $\ell(V(u), V(v)) \le q_1 \Phi_s(u, v)$. For the Thompson term:
- If $\beta \ge 1$, Lemma 4 gives $4s\,\tau(V(u), V(v)) \le \frac{\lambda}{\lambda + 2\alpha}\Phi_s(u, v)$.
- If $0 < \beta < 1$, Lemma 4 gives $|V(u)_k - V(v)_k| \le \beta(V(u)_k + V(v)_k) - 2\beta\delta$ for every $k$. By Lemma 1, $V(u)_k + V(v)_k \le 2(1 - (m-1)\alpha)$, so dividing by $V(u)_k + V(v)_k$ yields
  $$\frac{|V(u)_k - V(v)_k|}{V(u)_k + V(v)_k} \le \beta\!\left(1 - \frac{\delta}{1 - (m-1)\alpha}\right)$$
  for all $k$, where $0 < \frac{\delta}{1 - (m-1)\alpha} < \frac{\alpha}{1 - (m-1)\alpha} < 1$.

Setting
$$q(\alpha, m) := \max\!\left(2\lambda(1 - s),\; 1 - \frac{\alpha - \lambda s^2}{1 - (m-1)\alpha},\; \frac{\lambda}{\lambda + 2\alpha}\right) < 1,$$
we obtain $\Phi_s(V(u), V(v)) \le q(\alpha, m)\,\Phi_s(u, v)$ for all $u, v \in S_\alpha^{m-1}$. By the Banach contraction principle on the complete metric space $(S_\alpha^{m-1}, \Phi_s)$ (Lemma 2), $V$ has a unique fixed point $x^* \in S_\alpha^{m-1}$, and for every $x^{(0)} \in S^{m-1}$ we have $x^{(1)} = V(x^{(0)}) \in S_\alpha^{m-1}$ and $\|V^n(x^{(0)}) - x^*\|_1 \le \Phi_s(V^n(x^{(0)}), x^*) \le q(\alpha, m)^{n-1}\Phi_s(x^{(1)}, x^*) \to 0$.

**Proof of Part 2 ($\alpha = \alpha_m$).**
Set $\lambda = \lambda_m^* = \frac{1}{2}(1 + \frac{1}{\sqrt{m+1}})$ and $s = s_m := \sqrt{\frac{\alpha_m}{\lambda_m^*}} = 1 - \frac{1}{2\lambda_m^*} = \frac{1}{\sqrt{m+1}+1}$. Since $m \ge 3$, $s_m \le \frac{1}{3} < \frac{1}{2}$, $\lambda_m^* s_m^2 = \alpha_m$, and $2\lambda_m^*(1 - s_m) = 1$.

For any $u \ne v$ in $S_{\alpha_m}^{m-1}$, Lemma 3 gives $\ell(V(u), V(v)) \le \Phi_{s_m}(u, v)$ and Lemma 4 gives $4s_m \tau(V(u), V(v)) < \Phi_{s_m}(u, v)$ strictly. Hence $\Phi_{s_m}(V(u), V(v)) \le \Phi_{s_m}(u, v)$ for all $u, v \in S_{\alpha_m}^{m-1}$.

We claim that $T := V^2$ satisfies $\Phi_{s_m}(T(u), T(v)) < \Phi_{s_m}(u, v)$ for every $u \ne v$ in $S_{\alpha_m}^{m-1}$. Set $u_1 := V(u)$ and $v_1 := V(v)$. If $u_1 = v_1$, then $\Phi_{s_m}(T(u), T(v)) = 0 < \Phi_{s_m}(u, v)$. Suppose $u_1 \ne v_1$ and assume for contradiction that $\Phi_{s_m}(V(u_1), V(v_1)) = \Phi_{s_m}(u, v)$. By non-expansiveness of $V$, $\Phi_{s_m}(V(u_1), V(v_1)) = \Phi_{s_m}(u_1, v_1) = \Phi_{s_m}(u, v)$. By Lemma 4 applied to $(u, v)$,
$$4s_m\,\tau(u_1, v_1) < \Phi_{s_m}(u, v) = \Phi_{s_m}(u_1, v_1),$$
so $\tau(u_1, v_1) < \frac{\Phi_{s_m}(u_1, v_1)}{4s_m} = \beta(u_1, v_1)$ strictly. By the strictness clause of Lemma 3 applied to $(u_1, v_1)$, $\ell(V(u_1), V(v_1)) < 2\lambda_m^*(1 - s_m)\Phi_{s_m}(u_1, v_1) = \Phi_{s_m}(u_1, v_1)$. Combined with Lemma 4 applied to $(u_1, v_1)$, which gives $4s_m\tau(V(u_1), V(v_1)) < \Phi_{s_m}(u_1, v_1)$, we obtain $\Phi_{s_m}(V(u_1), V(v_1)) < \Phi_{s_m}(u_1, v_1)$, a contradiction. Thus $T = V^2$ is strictly contractive on $(S_{\alpha_m}^{m-1}, \Phi_{s_m})$.

By Edelstein's fixed-point argument on the compact metric space $(S_{\alpha_m}^{m-1}, \Phi_{s_m})$: the continuous function $x \mapsto \Phi_{s_m}(x, T(x))$ attains its minimum at some $x^* \in S_{\alpha_m}^{m-1}$; if $T(x^*) \ne x^*$, strict contractivity gives $\Phi_{s_m}(T(x^*), T^2(x^*)) < \Phi_{s_m}(x^*, T(x^*))$, contradiction, so $T(x^*) = x^*$. Uniqueness of the fixed point of $T$ is immediate from strict contractivity. Since $T(V(x^*)) = V(T(x^*)) = V(x^*)$, uniqueness gives $V(x^*) = x^*$. For any $y \in S_{\alpha_m}^{m-1}$, the sequence $a_k := \Phi_{s_m}(T^k(y), x^*)$ is non-increasing and bounded below by $0$, hence converges to some $L \ge 0$; any cluster point $z \in S_{\alpha_m}^{m-1}$ of $\{T^k(y)\}$ satisfies $\Phi_{s_m}(T(z), x^*) = L = \Phi_{s_m}(z, x^*)$, forcing $z = x^*$ and $L = 0$, so $T^k(y) \to x^*$. Applying this to $y = V(x^{(0)})$ and $y = V^2(x^{(0)})$ for any $x^{(0)} \in S^{m-1}$ shows that both $V^{2k+1}(x^{(0)}) \to x^*$ and $V^{2k+2}(x^{(0)}) \to x^*$, hence $\lim_{n \to \infty} V^n(x^{(0)}) = x^*$. $\square$

*(Remark on $m = 2$: For $m = 2$, the $\Phi_s$ contraction criterion above yields the valid but non-sharp sufficiency threshold $\frac{1}{4}(1 - 1/\sqrt{3}) \approx 0.1057$, strictly above the exact value $\alpha_2 = (3 - \sqrt{7})/4 \approx 0.0886$ proved in Theorem 2; sharpness of the $\Phi_s$ bound requires $m \ge 3$, where the auxiliary set $A = \{3, \dots, m\}$ in Part 3 is non-empty.)*

### 3.5. Proof of Theorem 1, Part 3 (Sharp Necessity via Explicit Period-2 Orbits)

Let $m \ge 3$ and $\alpha \in (0, \alpha_m)$, so $\lambda := 1 - m\alpha \in (\lambda_m^*, 1)$. Partition $\{1, \dots, m\}$ into $\{1\}$, $\{2\}$, and $A := \{3, \dots, m\}$ (non-empty since $m \ge 3$). Define the symmetric heredity coefficients $P_{ij,k} = \alpha + \lambda \widetilde{P}_{ij,k}$ by setting
$$\widetilde{P}_{ij,1} = 1 \text{ if } (i,j) \in \{(2,2)\} \cup (\{2\} \times A) \cup (A \times \{2\}),$$
$$\widetilde{P}_{ij,2} = 1 \text{ if } (i,j) \in \{(1,1)\} \cup (\{1\} \times A) \cup (A \times \{1\}),$$
$$\widetilde{P}_{ij,3} = 1 \text{ if } (i,j) \in \{(1,2), (2,1)\} \cup (A \times A),$$
and $\widetilde{P}_{ij,k} = 0$ otherwise. Clearly $\widetilde{P}_{ij,k} = \widetilde{P}_{ji,k} \ge 0$, $\sum_{k=1}^m \widetilde{P}_{ij,k} = 1$, and $\min_{i,j,k} P_{ij,k} = \alpha$. Letting $s_A(x) := \sum_{i=3}^m x_i = 1 - x_1 - x_2$, the operator $V^{(m,\alpha)}$ acts by
$$(V^{(m,\alpha)}(x))_1 = \alpha + \lambda(x_2^2 + 2 s_A(x) x_2) = \alpha + \lambda x_2(2 - 2x_1 - x_2),$$
$$(V^{(m,\alpha)}(x))_2 = \alpha + \lambda(x_1^2 + 2 s_A(x) x_1) = \alpha + \lambda x_1(2 - 2x_2 - x_1),$$
$$(V^{(m,\alpha)}(x))_3 = \alpha + \lambda(s_A(x)^2 + 2 x_1 x_2), \qquad (V^{(m,\alpha)}(x))_k = \alpha \quad (4 \le k \le m).$$

Set $S := 2 - \frac{1}{\lambda} > 0$ and $P_0 := \frac{\alpha}{\lambda} = \frac{1 - \lambda}{m\lambda} > 0$. Since $\lambda > \lambda_m^* = \frac{1}{2}(1 + \frac{1}{\sqrt{m+1}})$, the quadratic $4(m+1)\lambda^2 - 4(m+1)\lambda + m$ is strictly positive, whence
$$\Delta := S^2 - 4 P_0 = \frac{m(2\lambda - 1)^2 - 4\lambda(1 - \lambda)}{m\lambda^2} = \frac{4(m+1)\lambda^2 - 4(m+1)\lambda + m}{m\lambda^2} > 0.$$
Let $y_1 := \frac{S - \sqrt{\Delta}}{2}$ and $y_2 := \frac{S + \sqrt{\Delta}}{2}$ be the two distinct roots of $t^2 - S t + P_0 = 0$. Since $S > 0$ and $P_0 > 0$, we have $0 < y_1 < y_2$. Define
$$u_3 := 1 - S - (m-3)\alpha = \frac{1 - \lambda}{\lambda} - (m-3)\alpha = \alpha\!\left(m\left(\frac{1}{\lambda} - 1\right) + 3\right) > 3\alpha > 0,$$
and set
$$u := (y_1, y_2, u_3, \underbrace{\alpha, \dots, \alpha}_{m-3}), \qquad v := (y_2, y_1, u_3, \underbrace{\alpha, \dots, \alpha}_{m-3}).$$
Note that $\sum_{k=1}^m u_k = y_1 + y_2 + (1 - S - (m-3)\alpha) + (m-3)\alpha = 1$, all coordinates of $u$ and $v$ are strictly positive (so $u, v \in S^{m-1}$), and $u \ne v$ since $y_1 < y_2$. Once we verify $V^{(m,\alpha)}(u) = v$ and $V^{(m,\alpha)}(v) = u$ below, Lemma 1 automatically implies $u, v \in S_\alpha^{m-1}$.

Evaluating $V^{(m,\alpha)}(u)$ using $y_1 + y_2 = S = 2 - \frac{1}{\lambda}$ and $y_1 y_2 = P_0 = \frac{\alpha}{\lambda}$:
- $(V^{(m,\alpha)}(u))_1 = \alpha + \lambda y_2(2 - S - y_1) = \alpha + \lambda y_2(\frac{1}{\lambda} - y_1) = \alpha + y_2 - \lambda P_0 = y_2 = v_1$.
- $(V^{(m,\alpha)}(u))_2 = \alpha + \lambda y_1(2 - S - y_2) = \alpha + \lambda y_1(\frac{1}{\lambda} - y_2) = \alpha + y_1 - \lambda P_0 = y_1 = v_2$.
- $(V^{(m,\alpha)}(u))_k = \alpha = v_k$ for $4 \le k \le m$.
- Since $\sum_{k=1}^m (V^{(m,\alpha)}(u))_k = 1 = \sum_{k=1}^m v_k$, it follows that $(V^{(m,\alpha)}(u))_3 = v_3$.

By symmetry in coordinates $1$ and $2$, $V^{(m,\alpha)}(v) = u$. Thus $\{u, v\}$ is a non-trivial period-2 orbit, so $V^{(m,\alpha)}$ is not regular. $\square$

*(Remark on exact rational witnesses: Setting $\lambda(t) = \frac{t(2m - t)}{4m(m+1) - t^2}$ for any rational $t > 2(m+1) + 2\sqrt{m+1}$ makes $\Delta$ a rational square and yields exact rational QSOs and exact rational period-2 orbits $(u, v) \in \mathbb{Q}^m \times \mathbb{Q}^m$ arbitrarily close to $\alpha_m$, as verified with zero approximation in `verify.py`.)*

---

## 4. Complete Self-Contained Proof of Theorem 2 ($m = 2$)

Let $V: S^1 \to S^1$ be a QSO with $P_{ij,k} \ge \alpha \in (0, \frac{1}{2})$. Writing $x = (t, 1-t)$ with $t \in [0, 1]$ and $a = P_{11,1}$, $b = P_{12,1}$, $c = P_{22,1} \in [\alpha, 1-\alpha]$, the first coordinate evolves as
$$f(t) = a t^2 + 2b t(1-t) + c(1-t)^2 = A t^2 + B t + C, \qquad A = a - 2b + c,\; B = 2(b - c),\; C = c.$$
Note $f([0, 1]) \subset [\alpha, 1-\alpha] \subset (0, 1)$, so $f(0) > 0$ and $f(1) < 1$. Because $f(t) - t$ is at most quadratic with opposite signs at $0$ and $1$, $f$ has a unique fixed point $t^* \in (0, 1)$, and $f'(t^*) < 1$.

- **Case $A = 0$:** Then $2b = a + c$, so $B = a - c$ satisfies $|B| \le 1 - 2\alpha < 1$. Thus $f$ is a strict linear contraction on $[0, 1]$, hence regular.
- **Case $A \ne 0$:** Conjugate $f$ by the affine bijection $\psi(t) = A t + \frac{B}{2}$:
  $$\psi(f(t)) = g(\psi(t)), \qquad g(u) := u^2 + \mu,$$
  where
  $$\mu := AC + \frac{B}{2} - \frac{B^2}{4} = (a - 2b + c)c + (b - c) - (b - c)^2 = b(1 - b) - c(1 - a).$$
  For $a, b, c \in [\alpha, 1-\alpha]$, we have $b(1-b) \ge \alpha(1-\alpha)$ and $c(1-a) \le (1-\alpha)^2$, so
  $$\mu \ge \alpha(1-\alpha) - (1-\alpha)^2 = -(1-\alpha)(1-2\alpha).$$
  Now $-(1-\alpha)(1-2\alpha) \ge -\frac{3}{4} \iff 8\alpha^2 - 12\alpha + 1 \le 0 \iff \alpha \ge \frac{3 - \sqrt{7}}{4} = \alpha_2$ (for $\alpha \in (0, \frac{1}{2})$).

  Assume $\alpha \ge \alpha_2$, so $\mu \ge -\frac{3}{4}$. Since $f$ has a fixed point, $g(u) - u = u^2 - u + \mu = 0$ has real roots $u_1 \le u_2$ with $u_1 = \frac{1 - \sqrt{1 - 4\mu}}{2} \in [-\frac{1}{2}, \frac{1}{2}]$ and $u_2 = \frac{1 + \sqrt{1 - 4\mu}}{2} \ge \frac{1}{2}$. Because $f'(t^*) < 1$ and $g'(u_2) = 2u_2 \ge 1$, the unique fixed point in the compact $g$-invariant interval $J := \psi([0,1])$ is $u_1 = \psi(t^*)$. Any $u$ with $|u| \ge u_2$ satisfies $g^n(u) \ge u_2$ for all $n \ge 1$ (either fixed at $u_2$ or diverging to $+\infty$), so $u_2 \notin J$ implies $J \subset (-u_2, u_2)$.
  - If $\mu \ge 0$ (so $u_1 \ge 0$), then $g(J) \subset [\mu, u_2) \subset [0, u_2)$, on which $g$ is strictly increasing; hence every orbit is monotone after one step and converges to $u_1$.
  - If $-\frac{3}{4} \le \mu < 0$ (so $-\frac{1}{2} \le u_1 < 0$), observe that $g(\mu) = \mu(\mu + 1) < 0$, so $g([\mu, 0]) = [\mu, \mu^2 + \mu] \subset [\mu, 0]$. On $[\mu, 0]$, $g$ is strictly decreasing, so $g^2$ is strictly increasing. Moreover,
    $$g^2(u) - u = (u - u_1)(u - u_2)\!\left(\left(u + \frac{1}{2}\right)^2 + \mu + \frac{3}{4}\right),$$
    where $(u + \frac{1}{2})^2 + \mu + \frac{3}{4} \ge 0$ (vanishing only at $\mu = -\frac{3}{4}, u = -\frac{1}{2} = u_1$). Hence $g^2(u) > u$ on $[\mu, u_1)$ and $g^2(u) < u$ on $(u_1, 0]$, so for every $u \in [\mu, 0]$ the sequence $g^{2n}(u)$ is monotone and bounded in $[\mu, 0]$, hence converges to the unique fixed point $u_1$ of $g^2$ in $[\mu, 0]$; by continuity, $g^{2n+1}(u) \to g(u_1) = u_1$ as well. Finally, for any $u \in J \subset (-u_2, u_2)$, we have $g(u) \ge \mu$, and if $g^n(u) > 0$ for all $n \ge 1$ then $g^n(u)$ would be strictly decreasing (since $g(v) < v$ on $(u_1, u_2) \supset (0, u_2)$) and converge to a fixed point in $[0, u_2)$, impossible since $u_1 < 0$. Hence $g^N(u) \in [\mu, 0]$ for some $N \ge 1$, and $g^n(u) \to u_1$.

- **Necessity ($\alpha \in (0, \alpha_2)$):** Choose $a = b = \alpha$, $c = 1 - \alpha$, giving $f(t) = \alpha + (1 - 2\alpha)(1-t)^2$, $A = 1 - 2\alpha > 0$, $B = -2(1 - 2\alpha)$, and $\mu = -(1-\alpha)(1-2\alpha) < -\frac{3}{4}$. Then $h(u) := u^2 + u + \mu + 1 = 0$ has two distinct real roots $u_\pm = \frac{-1 \pm \sqrt{-3 - 4\mu}}{2}$, giving $t_\pm = (u_\pm - \frac{B}{2})/A = 1 + \frac{u_\pm}{1 - 2\alpha}$ with $t_- \ne t_+$, $f(t_-) = t_+$, and $f(t_+) = t_-$. Evaluating $h$ at the endpoints of $(-(1 - 2\alpha), 0)$ gives
  $$h(-(1 - 2\alpha)) = (1 - 2\alpha)(1 - 2\alpha - 1 - (1 - \alpha)) + 1 = \alpha + 2\alpha^2 > 0, \qquad h(0) = \mu + 1 = 3\alpha - 2\alpha^2 > 0,$$
  while the axis of symmetry $u = -\frac{1}{2}$ lies inside $(-(1 - 2\alpha), 0)$ (since $1 - 2\alpha > 1 - 2\alpha_2 = \frac{\sqrt{7} - 1}{2} > \frac{1}{2}$) with $h(-\frac{1}{2}) = \mu + \frac{3}{4} < 0$. Hence $-(1 - 2\alpha) < u_- < u_+ < 0$, so $0 < t_- < t_+ < 1$, and $\{t_-, t_+\}$ is a non-trivial period-2 orbit of $V$ in $S^1$. Thus $V$ is not regular.

- **Factor-of-2 note:** Writing $\gamma = 2\alpha = 1 - \lambda$, the condition $8\alpha^2 - 12\alpha + 1 = 0$ becomes $2\gamma^2 - 6\gamma + 1 = 0$, whose root in $(0, 1)$ is $\gamma_2 = \frac{3 - \sqrt{7}}{2} = 2\alpha_2$, which is consistent with the figure quoted in Theorem 7(2) of `arXiv:0902.4207v2` (erroneous under its own eqs. (4)–(5)). $\square$

---

## 5. Mandatory 7-Layer Prior-Art Clearance Audit

| Layer | Scope Checked | Method / Exact Query | Findings & Attribution |
|---|---|---|---|
| **1. Local git branches** | `D:\conjectures_tmp\unsolved-science-fork` and `C:\Users\s6lem\.t3\projects\conjectures` | `git branch -a` in both repos | Zero branches touching `FORM-20023` or `ARXM-30051` or QSO regularity thresholds. |
| **2. GitHub PRs (`Okidoki9903/unsolved-science`)** | Open & closed PRs by ID, authors, keywords | `gh api search/issues` for `FORM-20023`, `ARXM-30051`, `Ganikhodjaev`, `Ganikhodzhaev`, `Rozikov`, `"quadratic stochastic"`, `Sarymsakov` | `FORM-20023` has zero solution PRs (only closed spec-audit PR #764 and bulk spec-audit PR #3517). `ARXM-30051` has 3 PRs (#660 on Problem 11, #1808 on two attracting fixed points, #3137 on bistochastic limit cycles) — zero PRs on Problem 12 ($\alpha_m$). |
| **3. Verbatim primary source** | `arXiv:0902.4207v2` TeX source & `10.1142/S0219025711004365` metadata | Direct fetch of `https://arxiv.org/e-print/0902.4207` and OpenAlex API | Exact verbatim definitions (eqs. (3)–(5)), Theorem 7, and Problem 12 verified directly from source TeX. |
| **4. Literature search (2000–2026)** | Semantic Scholar (223 citing papers of IDAQP 2011 up to 2026), arXiv, web search | S2 citations API, arXiv API, web queries for `Sarymsakov`, `Saburov`, `alpha_m`, `1/(2m)`, `3 - sqrt(7)` | No published or arXiv paper solved Problem 12 for $m \ge 3$. Saburov (2016, 2017, 2019) studied nonlinear Markov / doubly stochastic / $p$-majorizing ergodicity without determining $\alpha_m$. |
| **5. DataCite Zenodo check** | `https://api.datacite.org/dois?prefix=10.5281&query=...` | Queries for `FORM-20023`, `Ganikhodzhaev`, `Sarymsakov quadratic stochastic`, `"quadratic stochastic operator" "regularity"`, `Rozikov "Problem 12"` | **Found** Yitzchak Shmalo, *On the regularity threshold of uniformly positive quadratic stochastic operators*, Zenodo [`10.5281/zenodo.24237325`](https://doi.org/10.5281/zenodo.24237325) (15 Nov 2026). Inspected full abstract verbatim: Shmalo proved $\alpha_2 = (3-\sqrt{7})/4$, constructed the lower-bound 2-cycle family $\alpha_m \ge (1 - 1/\sqrt{m+1})/(2m)$, and proved a non-matching Fisher–Rao upper bound $\alpha_m \le 2/(3m + 2 + \sqrt{m^2+12m+4})$ — explicitly leaving the exact value of $\alpha_m$ **open** for all $m \ge 3$. |
| **6. Separation of prior work vs new proof** | Explicit credit boundaries | — | Prior: Ganikhodzhaev–Sarymsakov (1988) $\alpha_m \le \frac{1}{2m}$; Shmalo (Nov 2026) $\alpha_2 = \frac{3-\sqrt{7}}{4}$, lower bound $\alpha_m \ge \frac{1}{2m}(1-\frac{1}{\sqrt{m+1}})$, and non-sharp Fisher–Rao upper bound. **New here:** (i) The hybrid $\ell_1$–Thompson metric $\Phi_s$ and Lemmas 3–4, closing Shmalo's gap completely to prove the **exact** threshold $\alpha_m = \frac{1}{2m}(1 - \frac{1}{\sqrt{m+1}})$ for every $m \ge 3$; (ii) explicit uniform Banach contraction constant $q(\alpha, m) < 1$ for $\alpha > \alpha_m$; (iii) closed-threshold regularity at $\alpha = \alpha_m$ via strict $V^2$ contractivity in $\Phi_{s_m}$; (iv) exact rational parametrization of period-2 witnesses arbitrarily close to $\alpha_m$. |
| **7. Ruthless self-audit** | All steps, edge cases, signs, $\beta \ge 1$ regime, critical boundary, $m=2$ proof | Analytic audit + `verify.py` (`python -O -W error`) | Verified $\beta \ge 1$ and $0 < \beta < 1$ cases separately; verified strictness of $V^2$ at $\alpha = \alpha_m$; verified $t_\pm \in (0, 1)$ for $m = 2$; verified all 729 extreme $m = 3$ QSOs exhaustively, continuous QSOs up to $m = 12$, and exact `Fraction` period-2 orbits for $m = 2, \dots, 15$ with zero warnings and zero errors. |

---

## 6. Computational Verification Summary

The standalone standard-library verifier `verify.py` (zero `assert` statements, zero third-party dependencies) passes `python -O -W error verify.py` with `ALL CHECKS PASSED`:
1. 60-digit `Decimal` verification of $4(m+1)(\lambda_m^*)^2 - 4(m+1)\lambda_m^* + m = 0$ and $2\lambda_m^*(1 - s_m) = 1$ for $m = 3, \dots, 30$.
2. Grid and randomized checks of the 4-quadrant inequality $(3)$ and the triangle inequality for $\tau$ and $\Phi_s$.
3. Zero-approximation `fractions.Fraction` verification of explicit period-2 orbits $V(u) = v, V(v) = u$ ($u \ne v$) within $10^{-13}$–$10^{-17}$ of $\alpha_m$ for every $m = 3, \dots, 15$.
4. Exhaustive verification over all $3^6 = 729$ extreme QSOs for $m = 3$ at both $\alpha = \frac{1}{12} + 0.005$ (uniform Banach bound $q < 1$) and exact critical $\alpha = \frac{1}{12}$ (non-expansive $V$ and strictly contractive $V^2$).
5. Stress-testing of continuous and extreme QSOs across $m \in \{3, 4, 5, 6, 8, 12\}$ in all parameter regimes ($\lambda \le \frac{1}{2}$, $\lambda \in (\frac{1}{2}, \lambda_m^*)$, and exact critical $\lambda = \lambda_m^*$).
6. Verification of $O(n^{-1/2})$ convergence and strict $\Phi_{s_m}$-Lyapunov decay of $V^2$ for the extremal operator $V^{(m, \alpha_m)}$ at $m = 3, \dots, 8$.
7. Exact `Fraction` period-2 witness at $\alpha = \frac{2}{23} < \alpha_2$ ($t_1 = \frac{6}{19} \leftrightarrow t_2 = \frac{9}{19}$) and dense verification of Theorem 2 at $m = 2$.

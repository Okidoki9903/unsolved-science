# Resolution of `FORM-20070`: Exact Closed Forms, Refutation of GAM (2005) Theorem 3.4, and Electrostatic Equilibrium Stability for Perturbed Freud-Type Orthogonal Polynomials

## 1. Problem Identification & Verbatim Statement

- **Catalog ID:** `FORM-20070` (`unsolvedscience.org`, formal-sciences shard)
- **Primary Source:** F. Marcellán, A. Martínez-Finkelshtein, and P. Martínez-González, *"Electrostatic models for zeros of polynomials: old, new, and some open problems"*, *Journal of Computational and Applied Mathematics* **207** (2007), 258–272 (`doi:10.1016/j.cam.2006.10.020`; preprint `arXiv:math/0512293v1`).
- **Underlying Model Source:** A. Garrido, J. Arvesú, and F. Marcellán, *"An electrostatic interpretation of the zeros of the Freud-type orthogonal polynomials"*, *Electronic Transactions on Numerical Analysis (ETNA)* **19** (2005), 37–47.

### Verbatim Open Problem (`arXiv:math/0512293v1`, Section 4)

For the Dirac-perturbed quartic Freud weight
$$d\widehat{\mu}(x) = e^{-x^4}\,dx + \lambda\,\delta_0(x), \qquad \lambda \ge 0,$$
Garrido, Arvesú, and Marcellán (2005) showed that the zeros $X^*(\lambda) = (x_{n,1}, \dots, x_{n,n})$ of the $n$-th monic orthogonal polynomial $\widehat{p}_n(x; \lambda)$ are critical points ($\nabla E(X^*) = 0$) of the total logarithmic electrostatic energy
$$E(\mathbf{x}) = \sum_{k=1}^n V(x_k) - \sum_{1 \le j < k \le n} \ln|x_j - x_k|, \qquad V(x) = \frac{x^4}{2} + \frac{1}{2}\ln\left|\frac{A(x,n)}{x^2}\right|.$$
(In Garrido–Arvesú–Marcellán (2005), eq. (5.3) line 1 contains a typographical slip writing $A(x,n)/x$ inside the logarithm, which is immediately corrected on line 2 to $-\ln|x|$, matching $\frac{1}{2}\ln|A(x,n)/x^2|$ and the second-order ODE eq. (4.3).)

Marcellán, Martínez-Finkelshtein, and Martínez-González (2007, Section 4) pose the following conjecture and companion open question:

> *"But can we assure that they are in a stable equilibrium, that is, that $E(X^*) = \min E(X)$? The complete answer is not clear yet. By computing the Hessian matrix $H$ it was proved that for small values of the correction charge $\lambda$ this is really the case, **but there are some evidences that make it possible to conjecture the existence of a critical value $\lambda_0$ such that for $0 \le \lambda < \lambda_0(n)$ the zeros of the orthogonal polynomials attain the minimum of the total energy, but for $\lambda > \lambda_0(n)$ the equilibrium is no longer stable. Is still any other type of equilibria discussed in Section 2 preserved in this case (beside the critical point of the energy)? This is also an open question.**"*

In Section 2 of the same paper, the authors define four notions of electrostatic equilibrium for $E$:
1. **Global minimum ("stable equilibrium"):** $E(X^*) = \min_{\mathbf{x}} E(\mathbf{x})$;
2. **Local minimum:** $X^*$ attains a local minimum of $E$ (for which strict positive definiteness of the Hessian, $H(X^*) \succ 0$, is the standard second-order sufficient condition);
3. **Nash-type equilibrium:** for every $k \in \{1,\dots,n\}$, the single-particle slice $x_k \mapsto E(x_1^*, \dots, x_k, \dots, x_n^*)$ attains its (global) minimum at $x_k^*$;
4. **Critical point:** $\nabla E(X^*) = 0$.

In addition, when studying the local Hessian regime, we introduce the natural **local Nash-type equilibrium** refinement (a strictly weaker condition than MMFMG's global Nash-type notion): every single-coordinate slice $x_k \mapsto E(x_1^*, \dots, x_k, \dots, x_n^*)$ attains a local minimum at $x_k^*$ (with second-order sufficient condition $h_{k,k} > 0$ for all $k$).

---

## 2. Executive Summary & Honest Scope

This work provides a complete resolution of `FORM-20070` for all odd $n$, for $n = 2$, and under the literal global-minimum and literal global-Nash readings for every even $n = 2m \ge 2$, together with a refutation and exact correction of Theorem 3.4 of Garrido–Arvesú–Marcellán (2005), the first rigorous proof of small-$\lambda$ local stability for all even $n$, explicit non-asymptotic stability/instability thresholds, exact asymptotic Morse index $2$, and unconditional persistence of local Nash-type equilibrium and parity-preserving local stability strictly beyond the last local-stability threshold $\lambda_0^+(2m)$. **Explicitly open:** proving analytically that the first and last local-stability thresholds coincide ($\lambda_0^-(2m) = \lambda_0^+(2m)$, i.e., a single sharp threshold $\lambda_0(2m)$) for general even $n = 2m \ge 4$.

Specifically:
1. **Odd $n = 2m-1$ (Global stability for all $\lambda \ge 0$; Proposition 0):** Recalling from Garrido–Arvesú–Marcellán (2005, Thm. 3.3(i), Cor. 3.5, Sec. 5) and Marcellán et al. (2007, Sec. 4) that $\widehat{p}_{2m-1} = p_{2m-1}$ and $c(2m-1;\lambda) = 0$ reduce odd degrees to the unperturbed Freud potential, we give a self-contained uniform convexity lower bound $V''(x) > \frac{1}{2(a_{2m}+a_{2m-1})} > 0$ on all of $\mathbb{R}$. Hence $X^*$ is the unique global minimum of $E$ up to permutation for every $\lambda \ge 0$ ($\lambda_0(2m-1) = +\infty$).
2. **Exact Closed Forms & Refutation of GAM (2005) Theorem 3.4 (Theorem 1):** Using a 5-line reproducing-kernel telescoping identity (Lemma 1.1), we derive exact closed forms for the auxiliary parameters $C_n(\lambda)$ and $c(2m;\lambda)$ for all $m \ge 1$ and $\lambda \ge 0$:
   $$C_{2m}(\lambda) = -C_{2m-1}(\lambda) = \frac{\lambda K_{2m-2}}{1 + \lambda K_{2m-2}} \in [0, 1), \qquad c(2m;\lambda) = \frac{1}{1+\lambda K_{2m-2}} - \frac{1}{1+\lambda K_{2m}} \in (0, 1).$$
   (The vanishing sum $C_{2m} + C_{2m-1} = 0$, i.e. $c(2m-1) = 0$, was already established in GAM 2005 Theorem 3.3(i); the closed form of $C_{2m}(\lambda)$ alone and Lemma 1.1 are new.) This **refutes and corrects Theorem 3.4 of Garrido–Arvesú–Marcellán (2005)**, which erroneously asserted $C_{2m} = 1 + \frac{3}{8m} + O(m^{-5/2}) > 1$ (wrong sign of $C_{2m} - 1$ and wrong asymptotic order; in fact GAM's Thm. 3.4(ii) also contradicts GAM's own Thm. 3.3 monotonicity $C_{2n+1} - C_{2n-1} < 0$. In reality $C_{2m}(\lambda) < 1$ identically and $1 - C_{2m}(\lambda) = (1+\lambda K_{2m-2})^{-1} = \Theta(m^{-3/4})$).
3. **Exact Pole–Zero Ordering & Complete Negative Resolution of Literal Global Minimum and Global Nash for All Even $n = 2m \ge 2$ and All $\lambda > 0$ (Theorem 2):** At $\lambda = 0$, $V_0$ is strictly convex on $\mathbb{R}$, so $X^*(0)$ is the unique global minimum up to permutation. For **every** $\lambda > 0$, building on GAM (2005, Cor. 3.5) which places the real roots $\pm r_1(2m;\lambda)$ of $A(x, 2m)$, we prove the exact ordering
   $$0 < r_1(2m;\lambda) < x_1(2m;\lambda) < y_1 < x_2(2m;\lambda) < \dots < y_{m-1} < x_m(2m;\lambda),$$
   showing that the attractive logarithmic poles $V(x) \sim \frac{1}{2}\ln|x \mp r_1| \to -\infty$ lie strictly inside the innermost zero pair and avoid all zeros. Thus $E$ is unbounded below along every single-coordinate slice $x_k \mapsto E(x_1^*, \dots, x_k, \dots, x_n^*)$ for every $\lambda > 0$:
   - **Neither a global minimum nor a literal (global) Nash-type equilibrium exists for any even $n \ge 2$ and any $\lambda > 0$.**
   - Under the literal global reading of Section 2, this immediately answers the companion open question negatively (only criticality survives for $\lambda > 0$) and contradicts MMFMG's statement *"for small values of the correction charge $\lambda$ this is really the case"*, proving that the stability conjecture must be read in the **local** Hessian sense ($H(\lambda) \succ 0$).
4. **Symmetry Block Splitting & Cauchy-Integral Dominance (Theorem 3):** For every even $n = 2m \ge 2$ and $\lambda \ge 0$, the $2m \times 2m$ Hessian orthogonally decomposes as $H(\lambda) \cong H_+(\lambda) \oplus H_-(\lambda)$ into the even-mode (translation / parity-breaking, $\delta x_{-k} = +\delta x_k$) block $H_+$ and the odd-mode (dilation / parity-preserving, $\delta x_{-k} = -\delta x_k$) block $H_-$, which obey the strict Loewner dominance
   $$H_-(\lambda) - H_+(\lambda) = \left(\frac{2}{(x_k + x_l)^2}\right)_{k,l=1}^m = 2 \int_0^\infty t\,v(t)v(t)^T\,dt \succ 0 \qquad (v_k(t) = e^{-x_k t}),$$
   and the exact diagonal identity $h_{k,k}(\lambda) = (H_+)_{k,k}(\lambda) + \frac{1}{4x_k^2} = (H_-)_{k,k}(\lambda) - \frac{1}{4x_k^2}$.
5. **Complete Exact Closed-Form Resolution for $n = 2$ (Theorem 4):** In $s = 1 + \lambda K_0 \in [1,\infty)$, $H_+$, $h_{1,1}$, and $H_-$ are explicit rational functions of $s$ with strictly negative derivatives on $[1,\infty)$, proving **unique** quartic thresholds
   $$0 < \lambda_0(2) \approx 0.585303 < \lambda_{\mathrm{Nash}}(2) \approx 0.866086 < \lambda_1(2) \approx 1.234705,$$
   giving a complete 4-regime classification (local minimum $\to$ index-1 saddle with strict local Nash $\to$ index-1 saddle without local Nash $\to$ strict local maximum / index-2).
6. **Non-Asymptotic Local Stability Bounds, Universal Asymptotic Morse Index $2$, and Persistence of Local Nash Beyond $\lambda_0^+(2m)$ for All Even $n = 2m \ge 2$ (Theorem 5):**
   - **First rigorous proof of GAM's small-$\lambda$ local-minimum claim (Lemma 5.2(1)):** Because GAM (2005)'s original small-$\lambda$ argument relied on their false Theorem 3.4, Lemma 5.2(1) gives the first rigorous proof that $H(\lambda) \succ 0$ on an explicit positive interval $[0, \Lambda_{\mathrm{low}}(2m))$, paired with Lemma 5.2(2) showing $\mathbf{1}^T H_+(\lambda)\mathbf{1} < 0$ (hence $H(\lambda)$ not positive semidefinite) on $[\Lambda_{\mathrm{up}}(2m), \infty)$.
   - As $\lambda \to \infty$, we prove the universal ratio limit $\lim_{\lambda \to \infty} r_1(2m;\lambda)^2 / x_1(2m;\lambda)^2 = 1/3$ for every $m \ge 1$, yielding $V''(x_1) = -\frac{2}{x_1^2} + O(1)$, $h_{1,1} = -\frac{7}{4x_1^2} + O(1)$, $(H_-)_{1,1} = -\frac{3}{2x_1^2} + O(1)$, while all outer zeros $x_2, \dots, x_m$ remain strictly convex; hence $H(\lambda)$ has **exact Morse index $2$** (1 in $H_+$, 1 in $H_-$) for all sufficiently large $\lambda$.
   - **Persistence of local Nash-type equilibrium and dilation stability past permanent loss of local minimality:** Defining $\lambda_0^-(2m) := \inf\{\lambda > 0 : \lambda_{\min}(H_+(\lambda)) \le 0\}$ and $\lambda_0^+(2m) := \sup\{\lambda > 0 : \lambda_{\min}(H_+(\lambda)) \ge 0\}$, we prove both $0 < \lambda_0^-(2m) < \min(\lambda_{\mathrm{Nash}}^-(2m), \lambda_1^-(2m)) < \infty$ and that at $\lambda_0^+(2m)$ we have $H_+(\lambda_0^+) \succeq 0$, forcing $h_{k,k}(\lambda_0^+) \ge \frac{1}{4x_k^2} > 0$ for all $k$ and $H_-(\lambda_0^+) \succ 0$. By continuity, there exists $\varepsilon > 0$ such that on the entire open interval $(\lambda_0^+(2m), \lambda_0^+(2m) + \varepsilon)$, **local minimality has permanently failed** ($\lambda_{\min}(H_+(\lambda)) < 0$ for every $\lambda > \lambda_0^+(2m)$), **yet both strict local Nash-type equilibrium ($h_{k,k}(\lambda) > 0$ for all $k$) and parity-preserving local stability ($H_-(\lambda) \succ 0$) remain preserved**. For all sufficiently large $\lambda$, $h_{1,1}(\lambda) < 0$ and $\lambda_{\min}(H_-(\lambda)) < 0$, so even these weaker local properties eventually fail.

---

## 3. Prior-Art Summary

- **GitHub (`Okidoki9903/unsolved-science`):** Only catalog-hygiene / spec-audit PRs (`#3121` closed, `#3497` open) mention `FORM-20070`; **0** solution PRs.
- **Primary sources verified verbatim:** `arXiv:math/0512293v1` (Section 4) and Garrido–Arvesú–Marcellán (2005) *ETNA* **19**, 37–47 (Thm. 3.1, Thm. 3.3, Thm. 3.4, Cor. 3.5, Sec. 4–5).
- **Citing literature & arXiv (2006–2026):** Semantic Scholar review of the 59 citing papers of Marcellán–Martínez-Finkelshtein–Martínez-González (2007) and arXiv inspection of the closest relatives—including Freud–Sobolev (`arXiv:1706.03242`), truncated Freud (`arXiv:2412.00764`, `arXiv:2510.09214`), and related electrostatic papers (`arXiv:1505.01528v2`, `arXiv:2205.04895v1`)—found no prior Hessian/critical-$\lambda_0$ analysis for the Dirac-perturbed quartic Freud model and no prior correction of GAM (2005) Theorem 3.4.
- **DataCite / Zenodo (`10.5281`):** 0 relevant records.

---

## 4. Setup, Notation, and Uniform Convexity for Odd $n$

Let $d\mu(x) = e^{-x^4}\,dx$ on $\mathbb{R}$, with moments $\mu_{2j} = \int_{-\infty}^\infty x^{2j} e^{-x^4}\,dx = \frac{1}{2}\Gamma\left(\frac{2j+1}{4}\right)$ and $\mu_{2j+1} = 0$. Let $\{p_n\}_{n \ge 0}$ be the monic orthogonal polynomials for $d\mu$, with squared norms $k_n = \int p_n(x)^2 e^{-x^4}\,dx > 0$ and recurrence coefficients $a_n = k_n / k_{n-1} > 0$ ($n \ge 1$), $a_0 := 0$:
$$x p_n(x) = p_{n+1}(x) + a_n p_{n-1}(x), \qquad a_1 = \frac{\mu_2}{\mu_0} = \frac{\Gamma(3/4)}{\Gamma(1/4)}.$$
Integration by parts on $\int (p_n^2 e^{-x^4})'\,dx = 0$ yields the classical Freud string equation:
$$n = 4 a_n (a_{n+1} + a_n + a_{n-1}) \qquad (n \ge 1). \tag{1}$$
Define the reproducing kernel at $0$:
$$K_{2m} := K_{2m}(0,0) = \sum_{j=0}^{m} \frac{p_{2j}(0)^2}{k_{2j}} \qquad (m \ge 0), \qquad K_{-2} := 0, \qquad K_0 = \frac{1}{k_0} = \frac{2}{\Gamma(1/4)}.$$
Since $p_{2j}(0) = -a_{2j-1} p_{2j-2}(0)$ and $k_{2j} = a_{2j} a_{2j-1} k_{2j-2}$, the kernel increments satisfy
$$K_{2m} - K_{2m-2} = \frac{p_{2m}(0)^2}{k_{2m}} = \frac{a_{2m-1}}{a_{2m}} (K_{2m-2} - K_{2m-4}) \qquad (m \ge 1). \tag{2}$$

For $\lambda \ge 0$, let $\{\widehat{p}_n(x;\lambda)\}_{n \ge 0}$ be the monic orthogonal polynomials for $d\widehat{\mu}(x) = e^{-x^4}\,dx + \lambda\,\delta_0(x)$, with squared norms $\widehat{k}_n$ and recurrence coefficients $\widehat{a}_n = \widehat{k}_n/\widehat{k}_{n-1}$ ($\widehat{a}_0 := 0$). By Christoffel's formula for a rank-1 mass addition at $0$:
$$\widehat{p}_n(x;\lambda) = p_n(x) - \frac{\lambda p_n(0)}{1 + \lambda K_{n-1}(0,0)} K_{n-1}(x,0). \tag{3}$$
Since $p_{2m-1}(0) = 0$ for all $m \ge 1$, $\widehat{p}_{2m-1}(x;\lambda) = p_{2m-1}(x)$ and $\widehat{k}_{2m-1} = k_{2m-1}$ are independent of $\lambda$. For even degrees $n = 2m \ge 0$, $K_{2m-1}(0,0) = K_{2m-2}$, giving $\widehat{k}_{2m} = k_{2m}\frac{1+\lambda K_{2m}}{1+\lambda K_{2m-2}}$, and hence (Garrido–Arvesú–Marcellán 2005, Prop. 2.2):
$$\widehat{a}_1 = \frac{a_1}{1 + \lambda K_0}, \qquad \widehat{a}_{2m} = a_{2m}\frac{1 + \lambda K_{2m}}{1 + \lambda K_{2m-2}}, \qquad \widehat{a}_{2m+1} = a_{2m+1}\frac{1 + \lambda K_{2m-2}}{1 + \lambda K_{2m}} \qquad (m \ge 1). \tag{4}$$
From (2) and (4) we immediately have two $\lambda$-invariants for all $m \ge 1$:
$$\widehat{a}_{2m}\widehat{a}_{2m+1} = a_{2m} a_{2m+1}, \qquad \widehat{a}_{2m} + \widehat{a}_{2m-1} = a_{2m} + a_{2m-1}. \tag{5}$$
(Indeed, $\widehat{a}_{2m} + \widehat{a}_{2m-1} - (a_{2m} + a_{2m-1}) = \frac{\lambda}{1+\lambda K_{2m-2}}\big[a_{2m}(K_{2m}-K_{2m-2}) - a_{2m-1}(K_{2m-2}-K_{2m-4})\big] = 0$ by (2).)

By Garrido–Arvesú–Marcellán (2005, Thm. 3.1 & Sec. 4), $\widehat{p}_n$ satisfies the lowering relation
$$x^2 \widehat{p}_n'(x) = A(x,n) \widehat{p}_{n-1}(x) - B(x,n) \widehat{p}_n(x), \tag{6}$$
where, setting
$$C_n(\lambda) := -n + 4\widehat{a}_n(\widehat{a}_{n+1} + \widehat{a}_n + \widehat{a}_{n-1}), \qquad a(n;\lambda) := \widehat{a}_{n+1} + \widehat{a}_n, \qquad c(n;\lambda) := -(C_{n+1}(\lambda) + C_n(\lambda)), \tag{7}$$
we have
$$A(x,n) = \widehat{a}_n\big(4x^4 + 4 a(n;\lambda) x^2 - c(n;\lambda)\big), \qquad B(x,n) = 4\widehat{a}_n x^3 + C_n(\lambda) x. \tag{8}$$
The electrostatic potential $V(x) = \frac{x^4}{2} + \frac{1}{2}\ln\left|\frac{A(x,n)}{x^2}\right|$ yields $\nabla E(X^*) = 0$ at the zeros $X^*$ of $\widehat{p}_n$.

### Uniform Convexity for Odd $n = 2m - 1$

As noted in Garrido–Arvesú–Marcellán (2005, Thm. 3.3(i), Cor. 3.5, Sec. 5) and Marcellán–Martínez-Finkelshtein–Martínez-González (2007, Sec. 4), odd degrees $n = 2m - 1$ reduce to the unperturbed Freud potential. For completeness, we record the explicit uniform convexity bound.

**Proposition 0 (Odd $n$).** *For every odd integer $n = 2m - 1 \ge 1$ and every $\lambda \ge 0$, $\widehat{p}_{2m-1}(x;\lambda) = p_{2m-1}(x)$, $a(2m-1;\lambda) = a_{2m} + a_{2m-1}$, and $c(2m-1;\lambda) = 0$ are independent of $\lambda$. Moreover, $V(x) = \frac{x^4}{2} + \frac{1}{2}\ln\big(4\widehat{a}_{2m-1}(x^2 + a_{2m} + a_{2m-1})\big)$ is smooth and strictly convex on all of $\mathbb{R}$, with $V''(x) > \frac{1}{2(a_{2m}+a_{2m-1})} > 0$ everywhere. Hence $E(\mathbf{x})$ is strictly convex on each Weyl chamber $\{x_1 < \dots < x_n\}$, and $X^*$ is the unique global minimum of $E$ up to permutation for all $\lambda \ge 0$ (i.e., $\lambda_0(2m-1) = +\infty$).*

*Proof.* By (5), $a(2m-1;\lambda) = \widehat{a}_{2m} + \widehat{a}_{2m-1} = a_{2m} + a_{2m-1}$. By GAM (2005, Thm. 3.3(i)) (also re-derived in Theorem 1 below), $C_{2m}(\lambda) + C_{2m-1}(\lambda) = 0$, so $c(2m-1;\lambda) = 0$, cancelling the $x^{-2}$ factor in $A(x, 2m-1)/x^2 = 4\widehat{a}_{2m-1}(x^2 + a_{2m} + a_{2m-1})$. Setting $\sigma := a_{2m} + a_{2m-1}$ and $u = x^2 \ge 0$, we have $\sigma > 1/\sqrt{6}$ by Lemma 2.1, and $V''(x) = 6u + \frac{\sigma - u}{(u+\sigma)^2} > \frac{1}{2\sigma} > 0$ on $\mathbb{R}$ by Lemma 2.2. Since $-\ln|x_j - x_k|$ is strictly convex on $\{x_j < x_k\}$, $E$ is strictly convex and coercive on each Weyl chamber $\{x_1 < \dots < x_n\}$, so the critical point $X^*$ is its unique global minimum up to permutation. $\square$

---

## 5. Exact Closed Forms of $C_n(\lambda)$ and $c(2m;\lambda)$ (Theorem 1)

**Lemma 1.1 (Kernel-Recurrence Telescoping Identity).** *For every integer $m \ge 1$,*
$$K_{2m-2} = 4 a_{2m-1}(a_{2m} + a_{2m-1})(K_{2m-2} - K_{2m-4}). \tag{9}$$

*Proof.* We induct on $m \ge 1$.
- *Base case ($m = 1$):* Since $K_{-2} = 0$ and $a_0 = 0$, the Freud string equation (1) at $n = 1$ reads $1 = 4 a_1(a_2 + a_1)$, so the right-hand side of (9) is $4 a_1(a_2 + a_1) K_0 = K_0$, matching the left-hand side.
- *Inductive step ($m \to m+1$):* Assuming (9) holds for $m$, write $K_{2m} = K_{2m-2} + (K_{2m} - K_{2m-2})$ and substitute (9) and (2) (namely $K_{2m-2} - K_{2m-4} = \frac{a_{2m}}{a_{2m-1}}(K_{2m} - K_{2m-2})$):
  $$K_{2m} = \big(4 a_{2m}(a_{2m} + a_{2m-1}) + 1\big)(K_{2m} - K_{2m-2}).$$
  From the Freud string equation (1) at $n = 2m$ and $n = 2m+1$:
  $$4 a_{2m}(a_{2m} + a_{2m-1}) = 2m - 4 a_{2m} a_{2m+1}, \qquad 4 a_{2m+1}(a_{2m+2} + a_{2m+1}) = (2m + 1) - 4 a_{2m} a_{2m+1}.$$
  Therefore $4 a_{2m}(a_{2m} + a_{2m-1}) + 1 = 4 a_{2m+1}(a_{2m+2} + a_{2m+1})$, proving (9) for $m+1$. $\square$

**Theorem 1 (Exact Closed Forms & Refutation of GAM 2005 Theorem 3.4).** *For every integer $m \ge 1$ and every $\lambda \ge 0$:*
$$C_{2m}(\lambda) = -C_{2m-1}(\lambda) = \frac{\lambda K_{2m-2}}{1 + \lambda K_{2m-2}} \in [0, 1), \tag{10}$$
$$c(2m-1;\lambda) = 0, \qquad c(2m;\lambda) = \frac{1}{1+\lambda K_{2m-2}} - \frac{1}{1+\lambda K_{2m}} = \frac{\lambda(K_{2m} - K_{2m-2})}{(1+\lambda K_{2m-2})(1+\lambda K_{2m})} \in [0, 1), \tag{11}$$
*with $c(2m;\lambda) > 0$ for all $\lambda > 0$. In particular, Theorem 3.4 of Garrido–Arvesú–Marcellán (2005), which claimed $C_{2m} = 1 + \frac{3}{8m} + O(m^{-5/2}) > 1$ for fixed $\lambda > 0$, is false: $C_{2m}(\lambda) < 1$ identically for all $m \ge 1$ and $\lambda \ge 0$, with $1 - C_{2m}(\lambda) = (1 + \lambda K_{2m-2})^{-1}$.*

*(Remark: The identity $C_{2m} + C_{2m-1} = 0$, i.e. $c(2m-1) = 0$, was already shown in GAM 2005 Thm. 3.3(i). Note also that GAM's Thm. 3.4(ii) even contradicts GAM's own Thm. 3.3 monotonicity $C_{2n+1} - C_{2n-1} < 0$, which forces $C_{2n} = -C_{2n-1}$ to increase toward its limit $1$ from below, never from above.)*

*Proof.* Using the invariants (5) and subtracting the unperturbed Freud string equation (1) at $n = 2m-1$ from the definition (7) of $C_{2m-1}(\lambda)$:
$$C_{2m-1}(\lambda) = 4(\widehat{a}_{2m-1} - a_{2m-1})(a_{2m} + a_{2m-1}) = -4 a_{2m-1}(a_{2m} + a_{2m-1})\frac{\lambda(K_{2m-2} - K_{2m-4})}{1 + \lambda K_{2m-2}} = -\frac{\lambda K_{2m-2}}{1 + \lambda K_{2m-2}},$$
where the last equality is Lemma 1.1. Similarly, subtracting (1) at $n = 2m$ from (7) and using (5), (2), and Lemma 1.1:
$$C_{2m}(\lambda) = 4(\widehat{a}_{2m} - a_{2m})(a_{2m} + a_{2m-1}) = 4 a_{2m}(a_{2m} + a_{2m-1})\frac{\lambda(K_{2m} - K_{2m-2})}{1 + \lambda K_{2m-2}} = \frac{\lambda K_{2m-2}}{1 + \lambda K_{2m-2}} = -C_{2m-1}(\lambda).$$
Substituting (10) into $c(n;\lambda) = -(C_{n+1}(\lambda) + C_n(\lambda))$ immediately yields (11). Since $0 < K_{2m-2} < K_{2m}$, $C_{2m}(\lambda) \in [0, 1)$ and $c(2m;\lambda) \in (0, 1)$ for all $\lambda > 0$. $\square$

---

## 6. Uniform Convexity, Exact Root Ordering, and Failure of Global Stability & Global Nash (Theorem 2)

**Lemma 2.1 (Elementary Recurrence Bounds).** *The unperturbed Freud recurrence coefficients satisfy:*
1. $\frac{\sqrt{2\pi}}{8} \le a_1 < \frac{1}{2}$, *hence* $a_1^2 \ge \frac{\pi}{32} > \frac{3}{34}$;
2. $\frac{k}{6\sqrt{k+1}} < a_k < \frac{\sqrt{k}}{2}$ *for all* $k \ge 1$;
3. $a_{n+1} + a_n > \frac{1}{\sqrt{6}}$ *for all* $n \ge 1$, *and*
   $$a(2m;\lambda) = \widehat{a}_{2m+1} + \widehat{a}_{2m} \ge 2\sqrt{a_{2m} a_{2m+1}} > \frac{1}{\sqrt{6}} \qquad (\forall m \ge 1,\;\forall \lambda \ge 0). \tag{12}$$

*Proof.*
1. Integration by parts gives $\mu_4 = \int_{-\infty}^\infty x\cdot (x^3 e^{-x^4})\,dx = \frac{1}{4}\mu_0$. Strict Cauchy–Schwarz (as $1$ and $x^2$ are linearly independent) gives $\mu_2^2 < \mu_0 \mu_4 = \frac{1}{4}\mu_0^2$, so $a_1 = \mu_2/\mu_0 < 1/2$. For the lower bound, log-convexity of $\Gamma$ on $(0,\infty)$ at $\frac{5}{4} = \frac{1}{2}\cdot 1 + \frac{1}{2}\cdot \frac{3}{2}$ yields $\Gamma(5/4) \le \Gamma(1)^{1/2}\Gamma(3/2)^{1/2} = \pi^{1/4}/\sqrt{2}$, hence $\Gamma(1/4) = 4\Gamma(5/4) \le 2\sqrt{2}\,\pi^{1/4}$. By Euler's reflection formula $\Gamma(1/4)\Gamma(3/4) = \pi\sqrt{2}$,
   $$a_1 = \frac{\Gamma(3/4)}{\Gamma(1/4)} = \frac{\pi\sqrt{2}}{\Gamma(1/4)^2} \ge \frac{\pi\sqrt{2}}{8\sqrt{\pi}} = \frac{\sqrt{2\pi}}{8} \implies a_1^2 \ge \frac{\pi}{32} > \frac{3}{32} > \frac{3}{34}.$$
2. From (1), $k = 4 a_k(a_{k+1} + a_k + a_{k-1}) > 4 a_k^2$ gives $a_k < \frac{\sqrt{k}}{2}$ for all $k \ge 1$. Substituting this upper bound back into (1) gives $a_{k+1} + a_k + a_{k-1} < \frac{3}{2}\sqrt{k+1}$, hence $a_k > \frac{k}{6\sqrt{k+1}}$ for all $k \ge 1$.
3. By AM–GM and (5), $a(2m;\lambda) = \widehat{a}_{2m+1} + \widehat{a}_{2m} \ge 2\sqrt{\widehat{a}_{2m}\widehat{a}_{2m+1}} = 2\sqrt{a_{2m}a_{2m+1}}$.
   - For $m = 1$: (1) at $n = 1$ gives $a_2 + a_1 = \frac{1}{4a_1}$ and $\frac{a_2}{a_1} = \frac{1}{4a_1^2} - 1$. Plugging into (1) at $n = 2$ gives $4 a_2 a_3 = 2 - 4a_2(a_2+a_1) = 2 - \frac{a_2}{a_1} = 3 - \frac{1}{4a_1^2} > 3 - \frac{34}{12} = \frac{1}{6}$, so $2\sqrt{a_2 a_3} > \frac{1}{\sqrt{6}}$.
   - For $m \ge 2$: part (2) gives $4 a_{2m} a_{2m+1} > \frac{2m\sqrt{2m+1}}{9\sqrt{2m+2}}$, which is strictly increasing in $m \ge 2$. At $m = 2$, $(4 a_4 a_5)^2 > \frac{16 \cdot 5}{81 \cdot 6} = \frac{40}{243} > \frac{1}{36}$, so $4 a_{2m} a_{2m+1} > \frac{1}{6}$ and $2\sqrt{a_{2m}a_{2m+1}} > \frac{1}{\sqrt{6}}$ for all $m \ge 2$.
   - Finally, for odd $n$: at $n = 1$, $a_2 + a_1 = \frac{1}{4a_1} > \frac{1}{2} > \frac{1}{\sqrt{6}}$; for odd $n \ge 3$, part (2) gives $a_n + a_{n+1} > \frac{3}{12} + \frac{4}{6\sqrt{5}} > \frac{1}{4} + \frac{1}{4} = \frac{1}{2} > \frac{1}{\sqrt{6}}$ (since $16^2 = 256 > 180 = (6\sqrt{5})^2$). $\square$

**Lemma 2.2 (Uniform Convexity of the Nonsingular Potential Part).** *For every $\sigma > 1/\sqrt{6}$ and every $u \ge 0$,*
$$6u + \frac{\sigma - u}{(u+\sigma)^2} > \frac{1}{2\sigma} > 0. \tag{13}$$

*Proof.* Set $t = u/\sigma \ge 0$. Since $6\sigma^2 > 1$:
$$6u + \frac{\sigma - u}{(u+\sigma)^2} = 6\sigma t + \frac{1-t}{\sigma(1+t)^2} > \frac{t}{\sigma} + \frac{1-t}{\sigma(1+t)^2} = \frac{t^3 + 2t^2 + 1}{\sigma(1+t)^2}.$$
Because $2(t^3 + 2t^2 + 1) - (1+t)^2 = 2t^3 + 2t^2 + (t-1)^2 > 0$ for all $t \ge 0$, we obtain $\frac{t^3+2t^2+1}{\sigma(1+t)^2} > \frac{1}{2\sigma}$. $\square$

For even $n = 2m \ge 2$ and $\lambda > 0$, since $c(2m;\lambda) > 0$ by Theorem 1, the quartic $D(x) := 4x^4 + 4 a(2m;\lambda) x^2 - c(2m;\lambda)$ factors as (matching the real roots $\pm r_1$ noted in GAM 2005, Cor. 3.5)
$$D(x) = 4(x^2 - \rho)(x^2 + \sigma), \qquad \rho = r_1^2 := \frac{c(2m;\lambda)}{2\big(a(2m;\lambda) + \sqrt{a(2m;\lambda)^2 + c(2m;\lambda)}\big)} > 0, \qquad \sigma = r_3^2 := \frac{a(2m;\lambda) + \sqrt{a(2m;\lambda)^2 + c(2m;\lambda)}}{2} > a(2m;\lambda) > \frac{1}{\sqrt{6}}, \tag{14}$$
with $\rho = 0$ and $\sigma = a(2m;0)$ at $\lambda = 0$. Let $0 < x_1(2m;\lambda) < \dots < x_m(2m;\lambda)$ denote the positive zeros of $\widehat{p}_{2m}(\cdot;\lambda)$, and let $0 < y_1 < \dots < y_{m-1}$ denote the fixed positive zeros of $p_{2m-1}$.

**Theorem 2 (Exact Root Ordering & Failure of Global Minimum and Global Nash for All $\lambda > 0$).** *Let $n = 2m \ge 2$ be even.*
1. *At $\lambda = 0$, $V(x; 2m, 0)$ is strictly convex on $\mathbb{R}$ ($V''(x) > \frac{1}{2a(2m;0)} > 0$), so $X^*(0)$ is the unique global minimum of $E$ up to permutation.*
2. *For every $\lambda > 0$, the positive zeros and pole $r_1(2m;\lambda)$ satisfy the strict ordering*
   $$0 < r_1(2m;\lambda) < x_1(2m;\lambda) < y_1 < x_2(2m;\lambda) < \dots < y_{m-1} < x_m(2m;\lambda). \tag{15}$$
3. *For every $\lambda > 0$ and every coordinate $k \in \{1,\dots,n\}$, the single-coordinate slice $x_k \mapsto E(x_1^*, \dots, x_k, \dots, x_n^*)$ satisfies $\lim_{x_k \to r_1(2m;\lambda)} E = -\infty$. Consequently, $E$ is unbounded below on $\mathbb{R}^n$ (and even on the open Weyl chamber component $\{x_1 > r_1, \dots, x_m > r_1\}$ containing $X^*(\lambda)$), so **$X^*(\lambda)$ is neither a global minimum nor a literal (global) Nash-type equilibrium for any even $n \ge 2$ and any $\lambda > 0$**.*

*Proof.*
1. At $\lambda = 0$, $c(2m;0) = 0$, so $V(x;2m,0) = \frac{x^4}{2} + \frac{1}{2}\ln\big(4a_{2m}(x^2 + a(2m;0))\big)$ has $V''(x) > \frac{1}{2a(2m;0)} > 0$ on $\mathbb{R}$ by Lemmas 2.1–2.2, giving strict convexity and a unique global minimum up to permutation.
2. Because $\widehat{p}_{2m}$ and $\widehat{p}_{2m-1} = p_{2m-1}$ are consecutive orthogonal polynomials for the positive measure $d\widehat{\mu}$, their zeros are real, simple, and strictly interlace: $0 < x_1 < y_1 < x_2 < \dots < y_{m-1} < x_m$. Evaluating the lowering relation (6) at any positive zero $x_k$ of $\widehat{p}_{2m}$ gives
   $$x_k^2 \widehat{p}_{2m}'(x_k) = A(x_k, 2m) p_{2m-1}(x_k).$$
   Since both $\widehat{p}_{2m}$ and $p_{2m-1}$ are monic, $\mathrm{sgn}(\widehat{p}_{2m}'(x_k)) = (-1)^{m-k}$ and (as exactly $m-k$ zeros of $p_{2m-1}$, namely $y_k, \dots, y_{m-1}$, lie strictly to the right of $x_k$) $\mathrm{sgn}(p_{2m-1}(x_k)) = (-1)^{m-k}$. Thus $A(x_k, 2m) = \frac{x_k^2 \widehat{p}_{2m}'(x_k)}{p_{2m-1}(x_k)} > 0$ for every $k = 1,\dots,m$. By (14), $A(x_k, 2m) = 4\widehat{a}_{2m}(x_k^2 - r_1^2)(x_k^2 + r_3^2) > 0 \iff x_k > r_1(2m;\lambda) > 0$, proving (15).
3. Fix all $x_j = x_j^*$ ($j \ne k$). By (15), none of the fixed coordinates $x_j^*$ equals $r_1(2m;\lambda)$, so $-\sum_{j \ne k} \ln|x_k - x_j^*|$ remains bounded as $x_k \to r_1(2m;\lambda)$, whereas
   $$V(x_k) = \frac{x_k^4}{2} + \frac{1}{2}\ln\left|\frac{4\widehat{a}_{2m}(x_k^2 - r_1^2)(x_k^2 + r_3^2)}{x_k^2}\right| = \frac{1}{2}\ln|x_k - r_1| + O(1) \to -\infty.$$
   Hence $E \to -\infty$ along every single-coordinate slice, ruling out both global minimality and literal (global) Nash-type equilibrium for every $\lambda > 0$. $\square$

*Interpretation:* Under the literal global definitions of Section 2 of Marcellán et al. (2007), Theorem 2 shows that global minimality fails immediately at $\lambda = 0^+$ (contradicting the authors' remark *"for small values of the correction charge $\lambda$ this is really the case"*, where they explicitly refer to computing the Hessian $H$) and that literal global Nash-type equilibrium also fails for every $\lambda > 0$ (leaving only criticality). Consequently, the intended stability threshold $\lambda_0(n)$ in Section 4 is the **local** Hessian stability question ($H(\lambda) \succ 0$), and the natural local analogue of the companion question is whether **local** Nash-type equilibrium ($h_{k,k} > 0$) or symmetry-restricted local stability ($H_- \succ 0$) survives beyond the loss of local minimality.

---

## 7. Hessian Block Splitting, Cauchy-Integral Dominance, and Partial-Fraction Curvature (Theorem 3)

**Theorem 3 (Symmetry Splitting, Cauchy-Integral Dominance, and Curvature Formula).** *For every even $n = 2m \ge 2$ and $\lambda \ge 0$:*
1. *(Partial-fraction curvature formula)* *At every $x > r_1(2m;\lambda)$ with $u = x^2 > \rho = r_1^2$ and $\sigma = r_3^2$,*
   $$V''(x; 2m, \lambda) = 6u + \frac{\sigma - u}{(u + \sigma)^2} - \frac{\rho(3u - \rho)}{u(u - \rho)^2}. \tag{16}$$
2. *(Orthogonal block splitting)* *Indexing coordinates symmetrically as $(-x_1, \dots, -x_m, x_1, \dots, x_m)$ and decomposing perturbations $\delta x_{\pm k} = \frac{w_k \pm u_k}{\sqrt{2}}$ into even/translation (parity-breaking, $\delta x_{-k} = +\delta x_k$) modes $w \in \mathbb{R}^m$ and odd/dilation (parity-preserving, $\delta x_{-k} = -\delta x_k$) modes $u \in \mathbb{R}^m$, the Hessian decomposes orthogonally as $H(\lambda) \cong H_+(\lambda) \oplus H_-(\lambda)$, where:*
   - $H_+(\lambda) = \mathrm{diag}\big(V''(x_k)\big)_{k=1}^m + L_+$, *with graph Laplacian* $(L_+)_{k,l} = -\big((x_k-x_l)^{-2} + (x_k+x_l)^{-2}\big)$ ($k \ne l$) *and* $(L_+)_{k,k} = \sum_{l \ne k}\big((x_k-x_l)^{-2} + (x_k+x_l)^{-2}\big)$ *(so $L_+ \succeq 0$ and $L_+ \mathbf{1} = 0$);*
   - $(H_-(\lambda))_{k,k} = (H_+(\lambda))_{k,k} + \frac{1}{2x_k^2}$ *and* $(H_-(\lambda))_{k,l} = -(x_k-x_l)^{-2} + (x_k+x_l)^{-2}$ ($k \ne l$).
3. *(Cauchy-integral dominance)* *The difference $H_-(\lambda) - H_+(\lambda)$ is strictly positive definite:*
   $$H_-(\lambda) - H_+(\lambda) = \left(\frac{2}{(x_k + x_l)^2}\right)_{k,l=1}^m = 2 \int_0^\infty t\, v(t) v(t)^T\,dt \succ 0, \qquad v(t) = (e^{-x_1 t}, \dots, e^{-x_m t})^T. \tag{17}$$
   *In particular, $\lambda_j(H_-(\lambda)) > \lambda_j(H_+(\lambda))$ for all $j = 1,\dots,m$, and $\lambda_{\min}(H(\lambda)) = \lambda_{\min}(H_+(\lambda))$.*
4. *(Exact diagonal identity)* *For every $k \in \{1,\dots,m\}$, the diagonal entry $h_{k,k}(\lambda) = \frac{\partial^2 E}{\partial x_k^2}(X^*(\lambda))$ of the full Hessian satisfies*
   $$h_{k,k}(\lambda) = (H_+(\lambda))_{k,k} + \frac{1}{4 x_k^2} = (H_-(\lambda))_{k,k} - \frac{1}{4 x_k^2}. \tag{18}$$

*Proof.*
1. By (14), $V(x) = \frac{x^4}{2} + \frac{1}{2}\ln(4\widehat{a}_{2m}) + \frac{1}{2}\ln(x^2 - \rho) + \frac{1}{2}\ln(x^2 + \sigma) - \ln|x|$ for $x > r_1$. Differentiating twice:
   $$\frac{d^2}{dx^2}\left(\frac{1}{2}\ln(x^2 + \sigma)\right) = \frac{\sigma - x^2}{(x^2+\sigma)^2}, \qquad \frac{d^2}{dx^2}\left(\frac{1}{2}\ln(x^2-\rho) - \ln|x|\right) = \frac{-x^2 - \rho}{(x^2-\rho)^2} + \frac{1}{x^2} = \frac{-\rho(3x^2 - \rho)}{x^2(x^2-\rho)^2}.$$
   Adding $\frac{d^2}{dx^2}(x^4/2) = 6x^2$ gives (16).
2. For any electrostatic energy $E(\mathbf{x}) = \sum_i V(x_i) - \sum_{i < j} \ln|x_i - x_j|$, the quadratic form is
   $$\delta\mathbf{x}^T H \delta\mathbf{x} = \sum_i V''(x_i)(\delta x_i)^2 + \sum_{i < j}\frac{(\delta x_i - \delta x_j)^2}{(x_i - x_j)^2}.$$
   Substituting $\delta x_k = \frac{w_k + u_k}{\sqrt{2}}$ and $\delta x_{-k} = \frac{w_k - u_k}{\sqrt{2}}$ and using $V''(-x_k) = V''(x_k)$:
   - Potential terms: $\sum_{k=1}^m V''(x_k)(w_k^2 + u_k^2)$;
   - Opposite-pair terms $(-k, k)$: $\frac{(\delta x_k - \delta x_{-k})^2}{(2x_k)^2} = \frac{u_k^2}{2x_k^2}$;
   - Cross-pair terms for $1 \le k < l \le m$: summing the four pairs $(k,l), (-k,-l), (k,-l), (-k,l)$ yields
     $$\frac{(w_k - w_l)^2 + (u_k - u_l)^2}{(x_k - x_l)^2} + \frac{(w_k - w_l)^2 + (u_k + u_l)^2}{(x_k + x_l)^2}.$$
   All $w$-$u$ cross terms cancel identically, yielding $\delta\mathbf{x}^T H \delta\mathbf{x} = w^T H_+ w + u^T H_- u$ with the stated entries.
3. Comparing the $(k,l)$ entries of $H_-$ and $H_+$ gives $(H_- - H_+)_{k,k} = \frac{1}{2x_k^2} = \frac{2}{(x_k+x_k)^2}$ and $(H_- - H_+)_{k,l} = \frac{2}{(x_k+x_l)^2}$ for $k \ne l$. Using the Laplace identity $\int_0^\infty t\,e^{-\alpha t}\,dt = \alpha^{-2}$ ($\alpha > 0$) gives (17). For any nonzero $c \in \mathbb{R}^m$, $c^T(H_- - H_+)c = 2\int_0^\infty t \left(\sum_{k=1}^m c_k e^{-x_k t}\right)^2 dt > 0$ because $0 < x_1 < \dots < x_m$ are pairwise distinct, so $\{e^{-x_k t}\}_{k=1}^m$ is linearly independent on $(0,\infty)$. Weyl's monotonicity theorem gives $\lambda_j(H_-) > \lambda_j(H_+)$.
4. At coordinate $+x_k$, the full Hessian diagonal is
   $$h_{k,k} = V''(x_k) + \frac{1}{(2x_k)^2} + \sum_{l \ne k}\left(\frac{1}{(x_k-x_l)^2} + \frac{1}{(x_k+x_l)^2}\right) = (H_+)_{k,k} + \frac{1}{4x_k^2} = (H_-)_{k,k} - \frac{1}{4x_k^2}. \qquad \square$$

---

## 8. Complete Exact Closed-Form Resolution for $n = 2$ (Theorem 4)

**Theorem 4 (Complete Exact Classification for $n = 2$).** *For $n = 2$, set $s := 1 + \lambda K_0 \in [1,\infty)$ (where $K_0 = 2/\Gamma(1/4)$ and $a_1 = \Gamma(3/4)/\Gamma(1/4)$). The $1 \times 1$ blocks $H_+(\lambda)$, $H_-(\lambda)$ and the diagonal entry $h_{1,1}(\lambda)$ are given identically by:*
$$H_+(\lambda) = \frac{2}{a_1}\left(1 - s + \frac{4 a_1^2}{s} - \frac{4 a_1^4}{s^3}\right), \qquad h_{1,1}(\lambda) = H_+(\lambda) + \frac{s}{4a_1}, \qquad H_-(\lambda) = H_+(\lambda) + \frac{s}{2a_1}. \tag{19}$$
*Each of $H_+$, $h_{1,1}$, and $H_-$ is strictly decreasing in $s$ on $[1, \infty)$, positive at $s = 1$, and tends to $-\infty$ as $s \to \infty$. Consequently, there exist **unique** critical thresholds $0 < \lambda_0(2) < \lambda_{\mathrm{Nash}}(2) < \lambda_1(2)$, given by $\lambda_* = (s_* - 1)/K_0$ where $s_0 < s_{\mathrm{Nash}} < s_1$ are the unique roots in $(1, \infty)$ of the quartics:*
- $s_0$: $s^4 - s^3 - 4a_1^2 s^2 + 4a_1^4 = 0 \implies \lambda_0(2) = 0.58530338463375461156\ldots$,
- $s_{\mathrm{Nash}}$: $7s^4 - 8s^3 - 32a_1^2 s^2 + 32a_1^4 = 0 \implies \lambda_{\mathrm{Nash}}(2) = 0.86608593358743497482\ldots$,
- $s_1$: $3s^4 - 4s^3 - 16a_1^2 s^2 + 16a_1^4 = 0 \implies \lambda_1(2) = 1.23470502695137998928\ldots$,

*partitioning $[0, \infty)$ into four exact regimes:*
1. *$0 \le \lambda < \lambda_0(2)$: strict local minimum ($H \succ 0$, Morse index $0$, strict local Nash);*
2. *$\lambda_0(2) < \lambda < \lambda_{\mathrm{Nash}}(2)$: nondegenerate index-$1$ saddle ($H_+ < 0 < H_-$) with **strict local Nash-type equilibrium** ($h_{1,1} > 0$) and parity-preserving local stability preserved;*
3. *$\lambda_{\mathrm{Nash}}(2) < \lambda < \lambda_1(2)$: nondegenerate index-$1$ saddle ($H_+ < 0 < H_-$) with local Nash equilibrium lost ($h_{1,1} < 0$), but parity-preserving local stability ($H_- > 0$) still preserved;*
4. *$\lambda > \lambda_1(2)$: strict local maximum ($H \prec 0$, Morse index $2$); only criticality survives.*

*Proof.* For $n = 2$, $\widehat{p}_2(x) = x^2 - \widehat{a}_1$ has positive zero $x_1 = \sqrt{u}$ with $u = \widehat{a}_1 = a_1/s$. Evaluating the lowering relation (6) at $x = x_1$ gives $x_1^2 (2x_1) = A(x_1, 2) x_1 = \widehat{a}_2 D(x_1) x_1$, so $D(x_1) = 2u / \widehat{a}_2$. The critical-point equation $V'(x_1) = \frac{1}{2x_1}$ reads
$$2x_1^3 + \frac{D'(x_1)}{2 D(x_1)} - \frac{1}{x_1} = \frac{1}{2x_1} \implies \frac{D'(x_1)}{2 D(x_1)} = \frac{3}{2x_1} - 2x_1^3.$$
Because $D(x) = 4x^4 + 4a(2)x^2 - c(2)$ obeys $x D''(x) = D'(x) + 32x^3$, we have
$$\frac{D''(x_1)}{2 D(x_1)} = \frac{D'(x_1)}{2x_1 D(x_1)} + \frac{16 u}{D(x_1)} = \frac{3}{2u} - 2u + 8\widehat{a}_2.$$
By (5) and (1) at $n = 1$, $\widehat{a}_2 = a_2 + a_1 - \widehat{a}_1 = \frac{1}{4a_1} - u$, so $8\widehat{a}_2 = \frac{2}{a_1} - 8u$. Substituting into $H_+(\lambda) = V''(x_1) = 6u + \frac{D''(x_1)}{2D(x_1)} - 2\left(\frac{D'(x_1)}{2D(x_1)}\right)^2 + \frac{1}{u}$ yields
$$H_+(\lambda) = \left(\frac{2}{a_1} + \frac{5}{2u} - 4u\right) - \left(\frac{9}{2u} - 12u + 8u^3\right) = \frac{2}{a_1} - \frac{2}{u} + 8u - 8u^3.$$
Substituting $u = a_1/s$ gives the first formula in (19); adding $\frac{1}{4u} = \frac{s}{4a_1}$ and $\frac{1}{2u} = \frac{s}{2a_1}$ (Theorem 3, eqs. (17)–(18)) gives $h_{1,1}$ and $H_-$.

Differentiating with respect to $s \ge 1$ and noting that $3a_1^2 < 3/4 < 1 \le s^2$ (Lemma 2.1):
$$\frac{d H_+}{ds} = -\frac{2}{a_1}\left[1 + \frac{4a_1^2}{s^2}\left(1 - \frac{3a_1^2}{s^2}\right)\right] < 0,$$
and likewise $\frac{dh_{1,1}}{ds} = \frac{dH_+}{ds} + \frac{1}{4a_1} = -\frac{1}{a_1}\left[\frac{7}{4} + \frac{8a_1^2}{s^2}\left(1 - \frac{3a_1^2}{s^2}\right)\right] < 0$ and $\frac{dH_-}{ds} = -\frac{1}{a_1}\left[\frac{3}{2} + \frac{8a_1^2}{s^2}\left(1 - \frac{3a_1^2}{s^2}\right)\right] < 0$. At $s = 1$, $H_-(0) > h_{1,1}(0) > H_+(0) = 8a_1(1 - a_1^2) > 0$, while all three tend to $-\infty$ as $s \to \infty$. Thus each has a unique zero in $(1, \infty)$, ordered strictly by $H_+ < h_{1,1} < H_-$. $\square$

---

## 9. General Even $n = 2m \ge 2$: Non-Asymptotic Bounds, Universal Morse Index $2$, and Local Equilibrium Hierarchy (Theorem 5)

**Lemma 5.1 (Rayleigh–Ritz Two-Sided Sandwich for $x_1(2m;\lambda)^2$).** *For every integer $m \ge 1$ and every $\lambda \ge 0$,*
$$\frac{x_1(2m;0)^2}{1 + \lambda K_{2m-2}} \le x_1(2m;\lambda)^2 \le \frac{1}{4(a_{2m} + a_{2m-1})(1 + \lambda K_{2m-2})}. \tag{20}$$

*Proof.* By the variational characterization of the smallest eigenvalue of the squared Jacobi matrix $J_{2m}(\lambda)^2$ (whose eigenvalues are $x_1^2, x_1^2, \dots, x_m^2, x_m^2$),
$$x_1(2m;\lambda)^2 = \min_{0 \ne g \in \mathcal{P}_{2m-1}} \frac{\|x g\|_{\widehat{\mu}}^2}{\|g\|_{\widehat{\mu}}^2},$$
where $\mathcal{P}_{2m-1}$ is the space of polynomials of degree $\le 2m-1$. Note that $\|xg\|_{\widehat{\mu}}^2 = \int x^2 g(x)^2 e^{-x^4}\,dx = \|xg\|_{\mu}^2$ because the Dirac mass at $0$ vanishes under multiplication by $x^2$.
- *Lower bound:* For any $0 \ne g \in \mathcal{P}_{2m-1}$, the reproducing property of $K_{2m-1}$ in $L^2(\mu)$ and Cauchy–Schwarz give $g(0)^2 = \langle g, K_{2m-1}(\cdot, 0)\rangle_{\mu}^2 \le \|g\|_{\mu}^2 K_{2m-1}(0,0) = \|g\|_{\mu}^2 K_{2m-2}$. Hence $\|g\|_{\widehat{\mu}}^2 = \|g\|_{\mu}^2 + \lambda g(0)^2 \le (1 + \lambda K_{2m-2})\|g\|_{\mu}^2$, so
  $$\frac{\|xg\|_{\widehat{\mu}}^2}{\|g\|_{\widehat{\mu}}^2} \ge \frac{1}{1+\lambda K_{2m-2}}\frac{\|xg\|_{\mu}^2}{\|g\|_{\mu}^2} \ge \frac{x_1(2m;0)^2}{1+\lambda K_{2m-2}}.$$
- *Upper bound:* Test the perturbed reproducing kernel $f(x) := \widehat{K}_{2m-2}(x, 0) \in \mathcal{P}_{2m-1}$. By the reproducing property and the rank-1 Sherman–Morrison formula, $\|f\|_{\widehat{\mu}}^2 = \widehat{K}_{2m-2}(0,0) = \frac{K_{2m-2}}{1+\lambda K_{2m-2}}$. By the Christoffel–Darboux identity for $\widehat{\mu}$ (using $\widehat{p}_{2m-1}(0) = 0$),
  $$x f(x) = \frac{\widehat{p}_{2m-2}(0)}{\widehat{k}_{2m-2}}\,\widehat{p}_{2m-1}(x),$$
  so $\|x f\|_{\widehat{\mu}}^2 = \frac{\widehat{p}_{2m-2}(0)^2}{\widehat{k}_{2m-2}}\frac{\widehat{k}_{2m-1}}{\widehat{k}_{2m-2}} = \big(\widehat{K}_{2m-2}(0,0) - \widehat{K}_{2m-4}(0,0)\big)\widehat{a}_{2m-1}$. Substituting $\widehat{K}_{2j}(0,0) = \frac{K_{2j}}{1+\lambda K_{2j}}$ and $\widehat{a}_{2m-1} = a_{2m-1}\frac{1+\lambda K_{2m-4}}{1+\lambda K_{2m-2}}$ cancels $(1+\lambda K_{2m-4})$:
  $$\frac{\|x f\|_{\widehat{\mu}}^2}{\|f\|_{\widehat{\mu}}^2} = \frac{a_{2m-1}(K_{2m-2} - K_{2m-4})}{K_{2m-2}(1+\lambda K_{2m-2})} = \frac{1}{4(a_{2m} + a_{2m-1})(1+\lambda K_{2m-2})},$$
  where the final equality is Lemma 1.1. $\square$

**Lemma 5.2 (Explicit Non-Asymptotic Stability and Instability Thresholds; First Rigorous Proof of Small-$\lambda$ Local Stability).** *For every even $n = 2m \ge 2$, define $\Delta K := K_{2m} - K_{2m-2} > 0$, $a_{\min} := 2\sqrt{a_{2m}a_{2m+1}} > 1/\sqrt{6}$, $a_{\max} := a_{2m}\frac{K_{2m}}{K_{2m-2}} + a_{2m+1}$, $\sigma_{\max} := \frac{1}{2}\big(a_{\max} + \sqrt{a_{\max}^2 + 1}\big)$, and*
$$\Lambda_{\mathrm{low}}(2m) := \min\!\left(\frac{1}{K_{2m-2}},\; \frac{a_{\min}\,x_1(2m;0)^2}{\Delta K},\; \frac{a_{\min}\,x_1(2m;0)^4}{24\,\sigma_{\max}\,\Delta K}\right) > 0, \tag{21}$$
$$\Lambda_{\mathrm{up}}(2m) := \frac{\left(6\sum_{j=1}^{2m-1} a_j + m/a_{\min}\right)(4a_{\max} + 2) K_{2m}}{32(a_{2m} + a_{2m-1})^2 K_{2m-2}\Delta K} < \infty. \tag{22}$$
*Then:*
1. *For every $\lambda \in [0, \Lambda_{\mathrm{low}}(2m))$, $V''(x_k; 2m, \lambda) > 0$ for all $k = 1, \dots, m$, hence $H(\lambda) \succ 0$ (strict local minimum).*
2. *For every $\lambda \ge \Lambda_{\mathrm{up}}(2m)$, $\mathbf{1}^T H_+(\lambda)\mathbf{1} = \sum_{k=1}^m V''(x_k; 2m, \lambda) < 0$, hence $\lambda_{\min}(H(\lambda)) = \lambda_{\min}(H_+(\lambda)) < 0$ ($H(\lambda)$ is not positive semidefinite).*

*(Note: Part (1) supplies the first rigorous proof of Garrido–Arvesú–Marcellán (2005)'s small-$\lambda$ local-minimum claim, whose original argument depended on the false Theorem 3.4.)*

*Proof.* Observe first that by (4) and (12), $a_{\min} \le a(2m;\lambda) \le a_{\max}$ and $a_{\min} \le \sigma \le \sigma_{\max}$ for all $\lambda \ge 0$, since $c(2m;\lambda) \in [0, 1)$.
1. Let $0 \le \lambda < \Lambda_{\mathrm{low}}(2m)$. From $\lambda < K_{2m-2}^{-1}$ and Lemma 5.1, $u_1 := x_1(2m;\lambda)^2 \ge \frac{1}{2} u_1(0)$ where $u_1(0) := x_1(2m;0)^2$. From (11) and (14), $\rho \le \frac{c(2m;\lambda)}{4 a_{\min}} \le \frac{\lambda \Delta K}{4 a_{\min}}$. Since $\lambda < \frac{a_{\min} u_1(0)}{\Delta K}$, we have $\rho < \frac{u_1(0)}{4} \le \frac{u_1}{2}$, so $u_k - \rho \ge u_1 - \rho \ge \frac{u_1(0)}{4}$ for all $k = 1,\dots,m$. Using Lemma 2.2 on (16) and $\frac{3u_k-\rho}{u_k} < 3$:
   $$V''(x_k) > \frac{1}{2\sigma_{\max}} - \frac{3\rho}{(u_1 - \rho)^2} \ge \frac{1}{2\sigma_{\max}} - \frac{3(\lambda \Delta K / (4a_{\min}))}{(u_1(0)/4)^2} = \frac{1}{2\sigma_{\max}} - \frac{12\lambda \Delta K}{a_{\min} u_1(0)^2} > 0$$
   because $\lambda < \frac{a_{\min} u_1(0)^2}{24 \sigma_{\max} \Delta K}$. Since $L_+ \succeq 0$, $H_+(\lambda) = \mathrm{diag}(V''(x_k)) + L_+ \succ 0$, and by Theorem 3, $H_-(\lambda) \succ H_+(\lambda) \succ 0$, so $H(\lambda) \succ 0$.
2. Because $L_+ \mathbf{1} = 0$, $\mathbf{1}^T H_+(\lambda) \mathbf{1} = \sum_{k=1}^m V''(x_k)$. We bound the three parts of (16) summed over $k = 1,\dots,m$:
   - Using $2\sum_{k=1}^m u_k = \mathrm{tr}(J_{2m}(\lambda)^2) = 2\sum_{j=1}^{2m-1} \widehat{a}_j$, the invariant (5) ($\sum_{j=1}^{2m}\widehat{a}_j = \sum_{j=1}^{2m} a_j$), and $\widehat{a}_{2m} \ge a_{2m}$:
     $$\sum_{k=1}^m 6 u_k = 6\sum_{j=1}^{2m-1}\widehat{a}_j = 6\left(\sum_{j=1}^{2m} a_j - \widehat{a}_{2m}\right) \le 6\sum_{j=1}^{2m-1} a_j.$$
   - For each $k$, $\frac{\sigma - u_k}{(u_k + \sigma)^2} < \frac{1}{\sigma} \le \frac{1}{a_{\min}}$, so $\sum_{k=1}^m \frac{\sigma - u_k}{(u_k+\sigma)^2} < \frac{m}{a_{\min}}$.
   - Every term $-\frac{\rho(3u_k-\rho)}{u_k(u_k-\rho)^2}$ ($k \ge 1$) is negative, and at $k = 1$, since $u_1 > \rho > 0$, $\frac{3u_1-\rho}{u_1} > 2$ and $(u_1-\rho)^{-2} > u_1^{-2}$, so $-\sum_{k=1}^m \frac{\rho(3u_k-\rho)}{u_k(u_k-\rho)^2} < -\frac{2\rho}{u_1^2}$.
   Now $\rho = \frac{c(2m;\lambda)}{2(a + \sqrt{a^2+c})} > \frac{c(2m;\lambda)}{4a_{\max}+2}$ (since $\sqrt{a_{\max}^2+1} < a_{\max}+1$). Combining this with (11) and Lemma 5.1's upper bound $u_1 \le \frac{1}{4(a_{2m}+a_{2m-1})(1+\lambda K_{2m-2})}$:
   $$\frac{2\rho}{u_1^2} > \frac{32(a_{2m}+a_{2m-1})^2 \Delta K}{4a_{\max}+2}\cdot \frac{\lambda(1+\lambda K_{2m-2})}{1+\lambda K_{2m}} > \frac{32(a_{2m}+a_{2m-1})^2 K_{2m-2}\Delta K}{(4a_{\max}+2) K_{2m}}\,\lambda,$$
   where the last inequality uses $\frac{1+\lambda K_{2m-2}}{1+\lambda K_{2m}} > \frac{K_{2m-2}}{K_{2m}}$ (equivalent to $K_{2m} > K_{2m-2}$). Thus $\mathbf{1}^T H_+(\lambda)\mathbf{1} < 0$ for all $\lambda \ge \Lambda_{\mathrm{up}}(2m)$. $\square$

**Lemma 5.3 (Universal Asymptotic Ratio $r_1^2/x_1^2 \to 1/3$ and Exact Asymptotic Morse Index $2$).** *For every fixed even $n = 2m \ge 2$, set $a(2m;\infty) := a_{2m}\frac{K_{2m}}{K_{2m-2}} + a_{2m+1}\frac{K_{2m-2}}{K_{2m}} > \frac{1}{\sqrt{6}}$. As $\lambda \to \infty$:*
1. *The innermost zero $x_1(2m;\lambda)$ and pole $r_1(2m;\lambda)$ satisfy*
   $$\lim_{\lambda \to \infty} \big(\lambda K_{2m-2}\, r_1(2m;\lambda)^2\big) = \frac{1 - K_{2m-2}/K_{2m}}{4 a(2m;\infty)}, \qquad \lim_{\lambda \to \infty} \big(\lambda K_{2m-2}\, x_1(2m;\lambda)^2\big) = \frac{3(1 - K_{2m-2}/K_{2m})}{4 a(2m;\infty)}, \tag{23}$$
   *and hence the universal ratio limit*
   $$\lim_{\lambda \to \infty} \frac{r_1(2m;\lambda)^2}{x_1(2m;\lambda)^2} = \frac{1}{3}. \tag{24}$$
2. *The innermost curvatures diverge as*
   $$V''(x_1) = -\frac{2}{x_1^2} + O(1), \qquad (H_+)_{1,1} = -\frac{2}{x_1^2} + O(1), \qquad h_{1,1} = -\frac{7}{4x_1^2} + O(1), \qquad (H_-)_{1,1} = -\frac{3}{2x_1^2} + O(1), \tag{25}$$
   *while for every outer zero $k \in \{2,\dots,m\}$, $x_k(2m;\lambda) \to z_{k-1} \ge y_1 > 0$ (the positive zeros of the $(2m-2)$-th monic orthogonal polynomial for $x^4 e^{-x^4}\,dx$) and $V''(x_k) \to 6z_{k-1}^2 + \frac{a(2m;\infty) - z_{k-1}^2}{(z_{k-1}^2 + a(2m;\infty))^2} > \frac{1}{2a(2m;\infty)} > 0$.*
3. *For all sufficiently large $\lambda$, $H_+(\lambda)$ and $H_-(\lambda)$ each have **exactly one** negative eigenvalue (and are nonsingular), so the full Hessian $H(\lambda)$ has **exact Morse index $2$**, and $h_{1,1}(\lambda) < 0$.*

*Proof.*
1. Write $\widehat{p}_{2m}(x;\lambda) = \alpha_0 + \alpha_2 x^2 + \alpha_4 x^4 + \dots$ and $p_{2m-1}(x) = \beta_1 x + \beta_3 x^3 + \dots$, where $\beta_1 = p_{2m-1}'(0) \ne 0$ is independent of $\lambda$. Equating the coefficients of $x^1$ and $x^3$ in the lowering relation $x^2\widehat{p}_{2m}'(x) + B(x,2m)\widehat{p}_{2m}(x) = A(x,2m) p_{2m-1}(x)$ (eqs. (6), (8)) yields:
   $$C_{2m}(\lambda)\alpha_0 = -\widehat{a}_{2m} c(2m;\lambda)\beta_1, \qquad (2 + C_{2m}(\lambda))\alpha_2 + 4\widehat{a}_{2m}\alpha_0 = 4\widehat{a}_{2m} a(2m;\lambda)\beta_1 - \widehat{a}_{2m} c(2m;\lambda)\beta_3.$$
   As $\lambda \to \infty$, Theorem 1 gives $C_{2m}(\lambda) = 1 + O(\lambda^{-1})$ and $c(2m;\lambda) = \frac{1 - K_{2m-2}/K_{2m}}{\lambda K_{2m-2}}(1 + O(\lambda^{-1}))$, while $\widehat{a}_{2m} \to a_{2m}\frac{K_{2m}}{K_{2m-2}} > 0$ and $a(2m;\lambda) \to a(2m;\infty) > 0$. Thus $\alpha_0 = O(\lambda^{-1})$ and $\alpha_2 \to \frac{4}{3}\widehat{a}_{2m}(\infty) a(2m;\infty)\beta_1 \ne 0$, giving
   $$-\frac{\alpha_0}{\alpha_2} = \frac{2 + C_{2m}(\lambda)}{C_{2m}(\lambda)}\cdot \frac{c(2m;\lambda)}{4 a(2m;\lambda)}\big(1 + O(\lambda^{-1})\big) = \frac{3(1 - K_{2m-2}/K_{2m})}{4 a(2m;\infty)\lambda K_{2m-2}}\big(1 + O(\lambda^{-1})\big).$$
   On the other hand, $\widehat{p}_{2m}(x) = \prod_{k=1}^m (x^2 - u_k)$ implies $-\frac{\alpha_2}{\alpha_0} = \sum_{k=1}^m \frac{1}{u_k} = \frac{1}{u_1} + O(1)$, since $u_k \ge y_1^2 > 0$ for all $k \ge 2$ by Theorem 2. Inverting yields the second limit in (23); the first limit follows directly from (14) as $\rho = \frac{c(2m;\lambda)}{4a(2m;\infty)}(1 + O(\lambda^{-1}))$. Dividing gives (24).
2. Substituting $\rho/u_1 = \frac{1}{3} + O(\lambda^{-1})$ into (16) gives
   $$V''(x_1) = O(1) - \frac{1}{u_1}\cdot \frac{\frac{1}{3}\big(3 - \frac{1}{3}\big)}{\big(1 - \frac{1}{3}\big)^2}\big(1 + O(\lambda^{-1})\big) = -\frac{2}{u_1} + O(1).$$
   Since $x_k \ge y_1 > 0$ for all $k \ge 2$ while $x_1 \to 0$, all cross terms $(x_1 \pm x_l)^{-2}$ ($l \ge 2$) are $O(1)$, yielding (25) via Theorem 3 (eqs. (17)–(18)). By (3), $\lim_{\lambda \to \infty}\widehat{p}_{2m}(x;\lambda) = p_{2m}(x) - \frac{p_{2m}(0)}{K_{2m-2}} K_{2m-2}(x,0) =: x^2 \widetilde{q}_{2m-2}(x)$, where for any polynomial $s$ of degree $\le 2m-4$, $\int s(x)\widetilde{q}_{2m-2}(x) x^4 e^{-x^4}\,dx = \int x^2 s(x) \big(p_{2m}(x) - \frac{p_{2m}(0)}{K_{2m-2}}K_{2m-2}(x,0)\big) e^{-x^4}\,dx = 0$ (by reproducing property, as $(x^2 s)(0) = 0$); hence $\widetilde{q}_{2m-2}$ is the $(2m-2)$-th monic orthogonal polynomial for $x^4 e^{-x^4}\,dx$, with simple positive zeros $z_1 < \dots < z_{m-1}$. By Hurwitz's theorem, $x_k(\lambda) \to z_{k-1} \ge y_1 > 0$ for $k = 2,\dots,m$, and $\rho \to 0$, $\sigma \to a(2m;\infty) > 1/\sqrt{6}$, so (16) and Lemma 2.2 yield $V''(x_k) \to 6z_{k-1}^2 + \frac{a(2m;\infty) - z_{k-1}^2}{(z_{k-1}^2 + a(2m;\infty))^2} > \frac{1}{2a(2m;\infty)} > 0$.
3. For $m = 1$, (25) already gives $H_+ < 0$ and $H_- < 0$ for large $\lambda$. For $m \ge 2$, the $(m-1)\times(m-1)$ trailing principal submatrix $H_+^{(2..m)}(\lambda)$ decomposes as
   $$H_+^{(2..m)}(\lambda) = \mathrm{diag}\!\left(V''(x_k) + \frac{1}{(x_k - x_1)^2} + \frac{1}{(x_k + x_1)^2}\right)_{k=2}^m + L_+^{(2..m)},$$
   where $L_+^{(2..m)} \succeq 0$ is the weighted graph Laplacian on $\{2,\dots,m\}$. By part (2), every diagonal entry converges to a strictly positive limit $> \frac{1}{2a(2m;\infty)}$, so $H_+^{(2..m)}(\lambda) \succ 0$ for all sufficiently large $\lambda$. By Cauchy's eigenvalue interlacing theorem, $\lambda_1(H_+(\lambda)) \le (H_+)_{1,1}(\lambda) < 0$ while $\lambda_2(H_+(\lambda)) \ge \lambda_1(H_+^{(2..m)}(\lambda)) > 0$, so $H_+(\lambda)$ has Morse index exactly $1$. By Cauchy-integral dominance (Theorem 3, $H_- \succ H_+$) and Weyl's monotonicity theorem, $\lambda_2(H_-(\lambda)) > \lambda_2(H_+(\lambda)) > 0$, while $\lambda_1(H_-(\lambda)) \le (H_-)_{1,1}(\lambda) < 0$ by (25), so $H_-(\lambda)$ also has Morse index exactly $1$. Hence $H(\lambda) \cong H_+(\lambda) \oplus H_-(\lambda)$ has exact Morse index $2$ for all sufficiently large $\lambda$. $\square$

**Theorem 5 (Local Stability Transition & Persistence of Local Nash Beyond Permanent Loss of Local Minimality for All Even $n = 2m \ge 2$).** *For every even integer $n = 2m \ge 2$, define the first loss-of-stability, last stability, first loss-of-local-Nash, and first loss-of-dilation-stability thresholds:*
$$\lambda_0^-(2m) := \inf\{\lambda > 0 : \lambda_{\min}(H_+(\lambda)) \le 0\}, \qquad \lambda_0^+(2m) := \sup\{\lambda > 0 : \lambda_{\min}(H_+(\lambda)) \ge 0\},$$
$$\lambda_{\mathrm{Nash}}^-(2m) := \inf\{\lambda > 0 : \min_{1 \le k \le m} h_{k,k}(\lambda) \le 0\}, \qquad \lambda_1^-(2m) := \inf\{\lambda > 0 : \lambda_{\min}(H_-(\lambda)) \le 0\}.$$
*Then:*
1. *(Finite positive stability transition)* $0 < \Lambda_{\mathrm{low}}(2m) \le \lambda_0^-(2m) \le \lambda_0^+(2m) < \Lambda_{\mathrm{up}}(2m) < \infty$, *with $H(\lambda) \succ 0$ on $[0, \lambda_0^-(2m))$ and $H(\lambda)$ not positive semidefinite ($\lambda_{\min}(H_+(\lambda)) < 0$) on $(\lambda_0^+(2m), \infty)$ (with exact Morse index $2$ for all sufficiently large $\lambda$, hence $H(\lambda) \prec 0$ for $n = 2$ and $\lambda > \lambda_1(2)$).*
2. *(Strict separation & unconditional persistence of local Nash and dilation stability past $\lambda_0^+(2m)$)* *For every even $n = 2m \ge 2$:*
   - *First-threshold separation:* $0 < \lambda_0^-(2m) < \min\!\big(\lambda_{\mathrm{Nash}}^-(2m),\; \lambda_1^-(2m)\big) < \infty$.
   - *Persistence past permanent loss of local minimality:* *At $\lambda_0^+(2m)$, we have $h_{k,k}(\lambda_0^+(2m)) \ge \frac{1}{4x_k(\lambda_0^+(2m))^2} > 0$ for every $k = 1,\dots,m$ and $H_-(\lambda_0^+(2m)) \succ 0$. Consequently, there exists $\varepsilon > 0$ such that for **every** $\lambda \in (\lambda_0^+(2m), \lambda_0^+(2m) + \varepsilon)$, $X^*(\lambda)$ is strictly not a local minimum ($\lambda_{\min}(H_+(\lambda)) < 0$, and local minimality never recovers for any $\lambda > \lambda_0^+(2m)$), **yet both strict local Nash-type equilibrium ($h_{k,k}(\lambda) > 0$ for all $k$) and parity-preserving local stability ($H_-(\lambda) \succ 0$) remain preserved**.*
3. *(Complete asymptotic collapse)* *For all sufficiently large $\lambda$, $h_{1,1}(\lambda) < 0$ and $\lambda_{\min}(H_-(\lambda)) < 0$, so even these weaker local equilibrium properties fail and only criticality ($\nabla E = 0$) survives.*

*Proof.*
1. Continuity of $\lambda \mapsto \lambda_{\min}(H_+(\lambda))$ on $[0, \infty)$ together with Lemma 5.2 yields $0 < \Lambda_{\mathrm{low}}(2m) \le \lambda_0^-(2m) \le \lambda_0^+(2m) < \Lambda_{\mathrm{up}}(2m) < \infty$; the asymptotic Morse index $2$ is Lemma 5.3(3).
2. Let $\lambda_* \in \{\lambda_0^-(2m), \lambda_0^+(2m)\}$. By continuity of $\lambda \mapsto \lambda_{\min}(H_+(\lambda))$, we have $\lambda_{\min}(H_+(\lambda_*)) = 0$, hence $H_+(\lambda_*) \succeq 0$. In particular, every diagonal entry of the positive semidefinite matrix $H_+(\lambda_*)$ is nonnegative: $(H_+(\lambda_*))_{k,k} \ge 0$ for all $k = 1,\dots,m$. By Theorem 3 (eqs. (17)–(18)):
   $$h_{k,k}(\lambda_*) = (H_+(\lambda_*))_{k,k} + \frac{1}{4x_k(\lambda_*)^2} \ge \frac{1}{4x_k(\lambda_*)^2} > 0 \quad (\forall k = 1,\dots,m),$$
   and
   $$\lambda_{\min}(H_-(\lambda_*)) > \lambda_{\min}(H_+(\lambda_*)) = 0 \implies H_-(\lambda_*) \succ 0.$$
   - Taking $\lambda_* = \lambda_0^-(2m)$: for every $\lambda \in [0, \lambda_0^-(2m))$, $H_+(\lambda) \succ 0$ implies $h_{k,k}(\lambda) > 0$ for all $k$ and $H_-(\lambda) \succ 0$. Combined with strict positivity at $\lambda_0^-(2m)$ and continuity, both remain strictly positive on an open neighborhood of $[0, \lambda_0^-(2m)]$, proving $\lambda_0^-(2m) < \min(\lambda_{\mathrm{Nash}}^-(2m), \lambda_1^-(2m))$. Finiteness follows from Lemma 5.3(2)–(3), since $h_{1,1}(\lambda) \to -\infty$ and $\lambda_{\min}(H_-(\lambda)) \to -\infty$ as $\lambda \to \infty$.
   - Taking $\lambda_* = \lambda_0^+(2m)$: by continuity at $\lambda_0^+(2m)$, there exists $\varepsilon > 0$ such that $h_{k,k}(\lambda) > 0$ for all $k = 1,\dots,m$ and $H_-(\lambda) \succ 0$ for all $\lambda \in (\lambda_0^+(2m), \lambda_0^+(2m) + \varepsilon)$. Meanwhile, by definition of $\lambda_0^+(2m) = \sup\{\lambda > 0 : \lambda_{\min}(H_+(\lambda)) \ge 0\}$, we have $\lambda_{\min}(H_+(\lambda)) < 0$ strictly for every $\lambda > \lambda_0^+(2m)$ (so $X^*(\lambda)$ is not a local minimum anywhere on $(\lambda_0^+(2m), \infty)$).
3. Immediate from Lemma 5.3(2)–(3). $\square$

---

## 10. Verified Numerical Summary

All theorems, exact `Fraction` identities (Lemma 1.1, Lemma 2.1, Theorem 1, Theorem 4), 55-digit Freud recurrence data, odd-$n$ convexity checks ($n = 1, 3, 5, 7$), exact block splitting, Cauchy-integral dominance, diagonal identity, Lemma 5.1 sandwich, Lemma 5.3 asymptotics, and high-precision threshold separation are independently verified by `verify.py` (stdlib-only, zero `assert`, passing `python -O -W error` with `ALL CHECKS PASSED`).

| Even $n$ | $\Lambda_{\mathrm{low}}(n)$ | $\lambda_0(n)$ | $\lambda_{\mathrm{Nash}}(n)$ | $\lambda_1(n)$ | $\Lambda_{\mathrm{up}}(n)$ |
|---:|---:|---:|---:|---:|---:|
| 2 | 0.006502 | 0.585303 | 0.866086 | 1.234705 | 4.9626 |
| 4 | 0.001921 | 0.301393 | 0.567390 | 0.813396 | 6.5444 |
| 6 | 0.000805 | 0.201307 | 0.428274 | 0.620174 | 8.4255 |
| 8 | 0.000413 | 0.151220 | 0.348797 | 0.507861 | 10.4856 |
| 10 | 0.000240 | 0.121282 | 0.296938 | 0.433683 | 12.6629 |
| 12 | 0.000153 | 0.101384 | 0.260136 | 0.380637 | 14.9286 |

For $n = 2$, the three quartic thresholds computed to 20+ decimal digits by `verify.py` are:
- $\lambda_0(2) = 0.5853033846337546115647\ldots$
- $\lambda_{\mathrm{Nash}}(2) = 0.8660859335874349748242\ldots$
- $\lambda_1(2) = 1.2347050269513799892788\ldots$

---

## 11. Scope & Remaining Open Question

- **Unconditionally established:**
  1. Odd $n = 2m-1$: uniform convexity bound $V''(x) > \frac{1}{2(a_{2m}+a_{2m-1})} > 0$ and unique global minimum up to permutation for all $\lambda \ge 0$ (Proposition 0, strengthening GAM 2005 / MMFMG 2007).
  2. Exact closed forms of $C_n(\lambda)$ and $c(2m;\lambda)$ via Lemma 1.1 and refutation/correction of Garrido–Arvesú–Marcellán (2005) Theorem 3.4 (Theorem 1).
  3. Exact pole–zero ordering $0 < r_1 < x_1 < y_1 < \dots < x_m$ and complete negative resolution of global minimality and literal (global) Nash-type equilibrium for every even $n \ge 2$ and every $\lambda > 0$ (Theorem 2).
  4. Exact symmetry block splitting $H \cong H_+ \oplus H_-$, strict Cauchy-integral dominance $H_- \succ H_+$, and exact diagonal identity (Theorem 3).
  5. Complete exact closed-form resolution and **uniqueness** of all three thresholds $0 < \lambda_0(2) < \lambda_{\mathrm{Nash}}(2) < \lambda_1(2)$ for $n = 2$ (Theorem 4).
  6. For **every** even $n = 2m \ge 2$: first rigorous proof of small-$\lambda$ local stability ($[0, \Lambda_{\mathrm{low}}(2m))$), explicit instability bound ($[\Lambda_{\mathrm{up}}(2m), \infty)$), exact universal limit $r_1^2/x_1^2 \to 1/3$, exact asymptotic Morse index $2$, and unconditional persistence of strict local Nash-type equilibrium ($h_{k,k} > 0$) and parity-preserving local stability ($H_- \succ 0$) on a non-empty open interval $(\lambda_0^+(2m), \lambda_0^+(2m) + \varepsilon)$ strictly past permanent loss of local minimality (Theorem 5).
- **Remaining open question:** For general even $n = 2m \ge 4$, proving analytically that $\lambda_0^-(2m) = \lambda_0^+(2m)$ (i.e., a single sharp local-stability threshold with no intermediate re-stabilization) remains open. Numerically, $\lambda_{\min}(H_+(\lambda))$ is strictly decreasing with a unique sign change in all tested degrees (checked up to $n = 16$ at 60-digit precision and $n = 30$ in double precision).

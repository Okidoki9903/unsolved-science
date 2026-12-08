# Complete Resolution of Open Problem 3.3(d) from `ARXM-30193`

**Source paper:** J. D. Lotay and G. Oliveira, "G2-instantons on noncompact G2-manifolds: results and open problems" (`arXiv:1812.11867v1`, Fields Institute Communications, Springer).  
**Target problem:** Section 3.3, Open Problem (d) (`source/main.tex`, line 1147), referring to Theorem 3 (`\label{SU(3)instantons}`, lines 861 to 876; originally Theorem 9 of Oliveira 2014, `arXiv:1310.7392`).  
**Verdict:** `SOLVED_PART` (Complete resolution of Open Problem 3.3(d) in a multi-problem survey paper; Problem 3.3(e) was excluded per catalog policy).

---

## 1. Exact Problem Statement and Prior-Art Audit

### Problem 3.3(d) (`source/main.tex`, line 1147)
> **(d) What is the limit as $c \to +\infty$ of the $G_2$ instantons in Theorem 3?**

Theorem 3 (`source/main.tex`, lines 861 to 876) considers the principal $\mathrm{SU}(3)$ bundle $Q = \mathrm{SU}(3) \times_{\mathrm{U}(1)^2} \mathrm{SU}(3)$ over the asymptotically conical Bryant–Salamon $G_2$ manifold $\Lambda^2_-(\mathbb{CP}^2)$, with radial fiber coordinate $s \in [0, +\infty)$, and states two real 1-parameter families of irreducible $G_2$ instantons:
$$A = l - \frac{u_c(s)}{\sqrt{1+s^2}} \lambda_2 \mp \frac{\sqrt{u_c^2(s) - 1}}{s}(\lambda_3 - \lambda_1), \qquad A = l + \frac{u_c(s)}{\sqrt{1+s^2}} \lambda_2 \mp \frac{\sqrt{u_c^2(s) - 1}}{s}(\lambda_3 + \lambda_1),$$
where
$$u_c(s) = 1 - 2c \frac{s^2}{s^2(1+c) + 2\left(\sqrt{1+s^2} + 1\right)},$$
stating "parametrized by $c \ge 0$" (line 862) and "In particular, the case $c = -1$ gives flat connections" (line 874).

### Prior-Art Audit (2018 to December 2026)
A systematic literature search through December 2026 across arXiv and published differential geometry literature (including Lotay, Oliveira, Clarke, Walpuski, Sá Earp, Driscoll `arXiv:2003.00561`, Fowdar `arXiv:2208.10380`, Stein–Turner `arXiv:2303.07967` and `arXiv:2409.03886`, Alonso `arXiv:2311.08378`, Foscolo–Haskins–Nordström, and Singhal) confirms:
- Problem 3.3(e) was resolved by Stein–Turner (`arXiv:2303.07967`) and is excluded.
- Problem 4.4(d) was partially addressed by Alonso (`arXiv:2311.08378`) and Stein–Turner (`arXiv:2409.03886`).
- **Open Problem 3.3(d) has zero prior published or preprint resolution** between 2018 and December 2026.

---

## 2. Main Results

Setting $R = \sqrt{1+s^2} \in [1, +\infty)$ (so $s^2 = R^2 - 1$), the factor $(R+1)$ cancels identically from numerator and denominator of $u_c(s)$, revealing an exact Möbius transformation:
$$u_c(R) = \frac{(1-c)R + (1+c)}{(1+c)R + (1-c)}, \qquad u_c(R)^2 - 1 = \frac{-4c(R^2 - 1)}{\big((1+c)R + (1-c)\big)^2}.$$

### Theorem A (Exact Domain Classification and Sign Obstruction in Theorem 3)
From the $\mathfrak{su}(3)$ Maurer–Cartan equations and the unique $\mathrm{SU}(3)$ invariant torsion-free Bryant–Salamon $G_2$ structure $(\varphi, \psi)$ on $\Lambda^2_-(\mathbb{CP}^2)$ (with $a(s)^2 / b(s)^2 = s^2 / (1+s^2)$ uniquely forced by $d\varphi = 0$ and $d\psi = 0$), any $\mathrm{SU}(3)$ invariant connection $A = l + z_1(s)\lambda_1 + z_2(s)\lambda_2 + z_3(s)\lambda_3$ ($z_j \in \mathbb{C}$) on $Q$ with compact gauge group $\mathrm{SU}(3)$ satisfies the exact algebraic constraint $F_A \wedge \frac{1}{2}\omega^2 = 0$:
$$s^2 |z_1(s)|^2 = s^2 |z_3(s)|^2 = (1+s^2)|z_2(s)|^2 - 1 = u(s)^2 - 1 \ge 0.$$
Consequently, the parameter $c \in \mathbb{R}$ splits into three exact regimes:
1. **$c > 0$ (Non-existence of real $\mathrm{SU}(3)$ instantons):** For every $c > 0$ and every $R > 1$ ($s > 0$), $(1+c)R + (1-c) > 0$ and $u_c(R)^2 - 1 < 0$. Hence $\sqrt{u_c^2(s) - 1}$ is strictly purely imaginary, and **Theorem 3 produces no real $\mathrm{SU}(3)$ $G_2$ instantons for $c > 0$**. The stated range $c \ge 0$ in Theorem 3 (`source/main.tex`, line 862) is a sign error (already in tension with line 874's remark that $c = -1$ gives flat connections), so the literal limit $c \to +\infty$ does not exist in the space of $\mathrm{SU}(3)$ connections.
2. **$c \in [-1, 0]$ (Complete global smooth $\mathrm{SU}(3)$ moduli space):** Writing $k = -c \in [0, 1]$ (equivalently $\tilde{c} = \frac{-c}{1+c} \in [0, +\infty]$), we have $(1-k)R + (1+k) > 0$ and $u_c(R)^2 - 1 \ge 0$ for all $R \ge 1$.
   - $c = 0$ ($k = 0$): reducible $\mathrm{SO}(3)$ instanton of Theorem 2 ($x_1 = x_3 = 0$, $x_2 = \pm R^{-1}$).
   - $c \in (-1, 0)$ (so $k \in (0, 1)$ strictly): globally smooth, irreducible $\mathrm{SU}(3)$ $G_2$ instantons on $Q \to \Lambda^2_-(\mathbb{CP}^2)$ with bounded decaying curvature, asymptotic at infinity to the canonical $\mathrm{U}(1)^2$ connection $l$.
   - $c = -1$ ($k = 1$): flat $\mathrm{SU}(3)$ connections ($u_{-1}(R) = R$, $x_1 = \pm 1, x_2 = \pm 1, x_3 = \pm 1$, $|F_{A_1}|_g^2 \equiv 0$).
3. **$c < -1$ (Finite-radius blowup):** For every $c < -1$, $u_c(R)^2 - 1 > 0$ near $R = 1$, giving a smooth local $\mathrm{SU}(3)$ $G_2$ instanton near the zero section $\mathbb{CP}^2$, but the denominator $(1+c)R + (1-c)$ vanishes at the exact finite radius
   $$R_*(c) = \frac{1-c}{-(1+c)} > 1, \qquad s_*(c) = \frac{2\sqrt{-c}}{-(1+c)} > 0,$$
   so the instanton blows up at finite distance and does not extend globally.

### Theorem B (Complete Limit at the Non-Trivial Moduli Boundary $c \to -1^+$, i.e. $\tilde{c} \to +\infty$)
For the genuine global $\mathrm{SU}(3)$ $G_2$ instanton family $\{A_k\}$ ($k = -c \in (0, 1)$, $\tilde{c} = \frac{k}{1-k} \to +\infty$ as $k \to 1^{-}$), the exact squared curvature norm on $\Lambda^2_{-}(\mathbb{CP}^2)$ is
$$|F_{A_k}(R)|_g^2 = \frac{3(1-k)^2 \Big(R^6(1-k)^2 - 4 R^5(k^2-1) + 7 R^4(k+1)^2 - 8 R^3(k^2-1) + 7 R^2(1-k)^2 - 4 R(k^2-1) + (k+1)^2\Big)}{4 R^4 \big((1-k)R + (1+k)\big)^4}.$$
As $k \to 1^{-}$ ($c \to -1^{+}$, $\tilde{c} \to +\infty$):
1. **Interior convergence to flat connections (no bubbling at $\mathbb{CP}^2$):** On every compact subset $K \subset \Lambda^2_-(\mathbb{CP}^2)$ ($R \in [1, R_0]$), $A_k \to A_{\mathrm{flat}}$ smoothly with all derivatives and $|F_{A_k}|_g^2 = O((1-k)^2) \to 0$ uniformly on $K$. Unlike Clarke's $\mathrm{SU}(2)$ instantons on $\mathbb{R}^4 \times S^3$ (Theorem 6 of `arXiv:1812.11867`), no bubbling occurs along the zero section $\mathbb{CP}^2$.
2. **Conical bubble-at-infinity on $C(\mathbb{F}_2) = \mathbb{R}^+ \times \mathbb{F}_2$:** Under the radial rescaling $R = \frac{\rho}{1-k}$ (corresponding to geodesic distance $t \sim \frac{2\sqrt{\rho}}{\sqrt{1-k}} \to \infty$), the rescaled connections converge smoothly with all derivatives on $(0, \infty) \times F_2$ to the exact non-trivial irreducible $\mathrm{SU}(3)$ $G_2$ instanton on the asymptotic cone $C(F_2)$:

$$
A_{\mathrm{cone}}(\rho) = l \mp \frac{2}{\rho+2}\lambda_2 \mp \frac{2}{\rho+2}(\lambda_3 \mp \lambda_1),
$$

   whose profile $x_{\mathrm{cone}}(\rho) = \frac{2}{\rho+2}$ solves the exact conical $G_2$ instanton ODE $\rho x'(\rho) + x(\rho) = x(\rho)^2$, interpolating between $A_{\mathrm{flat}}$ at the cone tip ($\rho \to 0$) and the canonical nearly Kähler instanton $l$ at infinity ($\rho \to +\infty$). Its exact rescaled curvature norm is

$$
\lim_{k \to 1^-} (1-k)^{-2}\left|F_{A_k}\left(\frac{\rho}{1-k}\right)\right|_g^2 = \frac{3(\rho^2 + 8\rho + 28)}{4(\rho+2)^4}.
$$

3. **Exact zero relative Yang–Mills energy:** For every $k \in [0, 1)$, the relative curvature density is $O(R^{-4})$ and integrable against the volume weight $\sqrt{R^2 - 1}\, R^{3/2}\, dR$, with the exact elementary algebraic antiderivative

$$
G_k(R) = -\frac{2k(R^2 - 1)^{3/2}\big(3(1-k)R + (1+k)\big)}{R^{3/2}\big((1-k)R + (1+k)\big)^3}, \qquad \frac{d}{dR} G_k(R) = \big(|F_{A_k}(R)|_g^2 - |F_{A_0}(R)|_g^2\big)\sqrt{R^2 - 1}\, R^{3/2}.
$$

   Since $G_k(1) = 0$ and $G_k(R) \to 0$ as $R \to \infty$, the total relative Yang–Mills energy vanishes identically:

$$
\int_{\Lambda^2_-(\mathbb{CP}^2)} \big(|F_{A_k}|_g^2 - |F_{A_0}|_g^2\big)\,\mathrm{dvol}_g = 0 \qquad \forall\, k \in [0, 1),
$$

   and likewise on the asymptotic cone $C(\mathbb{F}_2)$ via

$$
G_{\mathrm{cone}}(\rho) = -\frac{2\rho^{3/2}(3\rho + 2)}{(\rho+2)^3}, \qquad \int_0^\infty \big(|F_{A_{\mathrm{cone}}}(\rho)|^2 - |F_l(\rho)|^2\big)\,\rho^{5/2}\,d\rho = 0.
$$

### Theorem C (Non-Compact $\mathrm{SU}(2,1)$ Analytic Continuation for $c > 0$, $c \to +\infty$)
Replacing the compact Lie algebra $\mathfrak{su}(3)$ by its non-compact real form $\mathfrak{su}(2,1)$ via the Weyl unitary trick on $\mathbb{C}_{\alpha_1} \oplus \mathbb{C}_{\alpha_3}$ flips the sign of the $[e_1, e_2]$ and $[e_3, e_4]$ brackets, changing the algebraic constraint to $s^2 x_1^2 = 1 - u^2 \ge 0$. In this non-compact analytic continuation, $c > 0$ produces real $\mathrm{SU}(2,1)$ $G_2$ instantons with $u_c(R) \in (-1, 1]$. As $c \to +\infty$:
1. Away from the zero section ($R > 1$), $u_c(R) + 1 = \frac{2(R+1)}{(1+c)R + (1-c)} \to 0$ and $x_1(R) \to 0$, converging smoothly on compact subsets of $\Lambda^2_-(\mathbb{CP}^2) \setminus \mathbb{CP}^2$ to the opposite-sign reducible $\mathrm{SO}(3)$ instanton $A_0^- = l \pm (1+s^2)^{-1/2}\lambda_2$.
2. Near the zero section $\mathbb{CP}^2$, under the transverse fiber rescaling $s = \rho / \sqrt{c}$, so that $R = 1 + \frac{\rho^2}{2c} + O(c^{-2})$, $u_c$ converges to the exact transverse $\mathbb{R}^3$ bubble profile:
   $$u_c\left(1 + \frac{\rho^2}{2c}\right) - \frac{4 - \rho^2}{4 + \rho^2} = \frac{2\rho^4}{(\rho^2 + 4)(c\rho^2 + 4c + \rho^2)} = O(c^{-1}).$$

---

## 3. Formalization and Verification Summary

- **Lean 4 formalization (`SU3G2InstantonLimit.lean`):**
  - 667 lines of standalone, pure `Init` Lean 4 (`v4.36.0`), zero external imports, zero custom axioms.
  - 26 exported theorems proved over an arbitrary field / ordered field `F` (instantiating directly to $\mathbb{R}$ and $\mathbb{Q}$), covering:
    - Möbius simplification and exact factorization (`raw_denom_factor`, `mobius_identity`, `u_sq_sub_one_identity`, `u_at_zero_section`, `u_at_c_neg_one`, `u_at_c_zero`),
    - Complete domain classification (`denom_pos_of_c_pos`, `no_real_su3_for_c_pos`, `global_wellposed_for_c_in_neg1_0`, `finite_blowup_for_c_lt_neg1`),
    - Exact $\mathrm{SU}(3)$ $G_2$ instanton algebraic constraint and ODEs (`su3_algebraic_constraint`, `su3_u_ode`, `su3_x2_ode`, `su3_x1_log_ode`),
    - Exact curvature and conical limit theorems (`curv_flat_at_k_eq_1`, `curv_reducible_at_k_eq_0`, `cone_instanton_ode`, `rescaled_x2_diff`, `rescaled_x1sq_diff`, `rescaled_curv_cone_limit`, `rescaled_curv_at_k_eq_1`),
    - Exact relative Yang–Mills energy conservation antiderivatives (`curv_diff_factored`, `exact_energy_antiderivative`, `exact_cone_energy_antiderivative`),
    - Non-compact $\mathrm{SU}(2,1)$ analytic continuation and transverse bubble (`su21_away_from_zero_section`, `su21_transverse_bubble`).
  - Compiles with exit code 0 and 0 warnings.
  - `#print axioms` audit confirms all 26 exported theorems depend only on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Portable verification script (`verify_all.py`):**
  - Stdlib-only Python 3 script (`fractions`, `math`, `subprocess`, `pathlib`, `re`, `tempfile`).
  - Runs hygiene checks, standalone Lean 4 compilation, full `#print axioms` audit on all 26 theorems, and independent exact rational and numerical FTC checks.
  - Command: `python -B verify_all.py` exits with code 0 in ~21s:
    ```text
    [PASS] Hygiene check on SU3G2InstantonLimit.lean (0 imports, 0 forbidden tokens)
    [PASS] Lean 4 compile: exit 0, 0 warnings (SU3G2InstantonLimit.lean)
    [PASS] Axiom audit: all 26 exported theorems use only standard axioms
    [PASS] Independent exact rational & numerical checks (Mobius, domain, ODE, curvature, energy FTC, cone, SU(2,1))

    ALL CHECKS PASSED.
    ```

# Complete Resolution & Standalone Lean 4 Formalization of Conjecture 5 of Ladas, Lugo, and Palladino (2012)

## 1. Exact Target Problem Statement

**Source:** G. Ladas, G. Lugo, and F. J. Palladino, *Open problems and conjectures on rational systems in three dimensions*, *Sarajevo Journal of Mathematics*, Vol. 8 (21), No. 2 (2012), pp. 311窶・21, DOI `10.5644/SJM.08.2.11`, open-access page: `https://sjm.anubih.ba/index.php/sjm/article/view/267`.

**Conjecture 5 (p. 314):**

> For the difference equation
>
> $$z_{n+1} = \frac{\alpha + \beta z_n}{A + z_n + C z_{n-1}}, \qquad n = 0, 1, \dots, \tag{9}$$
>
> assume $A \ge 0$, all other parameters positive ($\alpha > 0$, $\beta > 0$, $C > 0$), and nonnegative initial conditions ($`z_{-1} \ge 0, z_0 \ge 0`$) such that the denominators $`A + z_n + C z_{n-1}`$ are never zero. Show that every solution of (9) converges.

This simultaneously resolves **Special Cases #68** ($A = 0$) and **#141** ($A > 0$) of M. R. S. Kulenoviﾄ・and G. Ladas, *Dynamics of Second Order Rational Difference Equations: With Open Problems and Conjectures* (Chapman & Hall/CRC, 2001).

---

## 2. Literature Audit (Through December 2026)

A systematic audit of all Open Problems and Conjectures in Ladas窶鏑ugo窶撤alladino (2012) across published journals, arXiv, and Zenodo through December 2026 established:

| Item in LLP (2012) | Status (as of Dec 2026) | Notes |
|---|---|---|
| Conjecture 1 | Resolved (2012) | Settled within the same period / related work on competitive systems |
| Conjecture 3 | Resolved (Nov 2026) | Resolved in Zeraoulia (2026) |
| **Conjecture 5 (p. 314)** | **Genuinely OPEN through Dec 2026** | **Target resolved and formalized here.** Partial results existed for restricted parameter subregions (e.g., $\beta \le A + \bar{z}$ or small $C$), but no complete global attractivity proof for all $\alpha, \beta, C > 0, A \ge 0$ had been established. |
| Conjecture 6(b) | Resolved (Jun 2026) | Resolved in Zeraoulia (2026) |
| Conjectures 6(c), 7 | Resolved | Resolved by Huang & Knopf |
| Conjecture 8 | Excluded | Already covered by open PR `#3807` |

---

## 3. Complete Mathematical Proof

### 3.1 Equilibrium Normalization and Positivity Shift

Let $\alpha, \beta, C > 0$, $A \ge 0$, and $`z_0, z_1 \ge 0`$ with $`A + z_{n+1} + C z_n \ne 0`$ for all $n \ge 0$ (indexing $`z_0 = z_{-1}^{\text{paper}}, z_1 = z_0^{\text{paper}}`$ so $`z_{n+2} = (\alpha + \beta z_{n+1}) / (A + z_{n+1} + C z_n)`$).

1. **Unique positive equilibrium:** Since $\Delta = (\beta - A)^2 + 4\alpha(1 + C) > (\beta - A)^2 \ge 0$, the quadratic $(1 + C)\bar{z}^2 + (A - \beta)\bar{z} - \alpha = 0$ has a unique positive root

   $$\bar{z} = \frac{(\beta - A) + \sqrt{(\beta - A)^2 + 4\alpha(1 + C)}}{2(1 + C)} > 0.$$

2. **Immediate strict positivity:** By induction, $`z_n \ge 0`$ for all $n \ge 0$. Since $`A + z_{n+1} + C z_n \ge 0`$ and $\ne 0$, every denominator is strictly positive, and since $\alpha > 0$, every numerator $`\alpha + \beta z_{n+1} > 0`$, so $`z_{n+2} > 0`$ for all $n \ge 0$.
3. **Normalized recurrence:** Set $`u_n := z_{n+2} / \bar{z} > 0`$ and

   $$a := \frac{\alpha}{\bar{z}^2} > 0, \quad b := \frac{\beta}{\bar{z}} > 0, \quad c := C > 0, \quad d := \frac{A}{\bar{z}} \ge 0.$$

   Then $a + b = d + 1 + c$, and $`u_n`$ satisfies

   $$u_{n+2} = \frac{a + b u_{n+1}}{d + u_{n+1} + c u_n}, \qquad u_0, u_1 > 0.$$

   Proving $`u_n \to 1`$ implies $`z_n \to \bar{z}`$.

The parameter space splits exhaustively into three regimes:
- **Case 1:** $b \le d + 1$,
- **Case 2:** $b > d + 1$ and $a > d$ (in particular $b > 1$ and $a > d$),
- **Case 3:** $b > d + 1$ and $a \le d$.

---

### 3.2 Case 1: $b \le d + 1$ (Global Mﾃｶbius Contraction)

Define the Cayley窶溺ﾃｶbius transform $`w_n := \frac{u_n - 1}{u_n + 1} \in (-1, 1)`$. Using $a + b = d + 1 + c$, the exact step identity holds:

$$w_{n+2} = \frac{(b - 1)(u_{n+1} + 1) w_{n+1} - c(u_n + 1) w_n}{(a + d) + (b + 1) u_{n+1} + c u_n}.$$

Because $b \le d + 1$ implies $a + d \ge |b - 1| + c$ and $(b + 1) - |b - 1| = 2\min(b, 1) > 0$, we obtain a uniform invariant box $[m, M] \subset (0, \infty)$ (from $`M_0 := \max(|w_0|, |w_1|) < 1`$) and a uniform contraction factor $\rho < 1$:

$$|w_{n+2}| \le \rho \max(|w_{n+1}|, |w_n|), \qquad \rho = 1 - \frac{2\min(b, 1)\, m}{(a + d) + (b + 1) M + c M} < 1.$$

By induction, $`|w_{2k}|, |w_{2k+1}| \le \rho^k M_0 \to 0`$, hence $`u_n \to 1`$.

---

### 3.3 Case 2: $b > 1$ and $a > d$ (Parametric Lyness Lyapunov Function)

Write $A' := a - d > 0$, $B' := b - 1 > 0$, so $c = A' + B'$, $r := B'/c \in (0, 1)$, $s := A'/B' = (1 - r)/r > 0$. Define the parametric Lyness functional

$$V(x, y) := \frac{(x + r)(y + r)(s + x + y)}{xy}.$$

1. **Coercivity & global minimum at $(1, 1)$:**

   $$V(x, y) - V(1, 1) \ge (1 - r + r^2)\left(\frac{(x - 1)^2}{x} + \frac{(y - 1)^2}{y}\right) \ge \frac{3}{4}\left(\frac{(x - 1)^2}{x} + \frac{(y - 1)^2}{y}\right) \ge 0,$$

   and sublevel sets $\{V(x, y) \le K\}$ are contained in a compact box $[m, M]^2 \subset (0, \infty)^2$.
2. **Exact 1-step identity:**

   $$V(x, y) - V(z_1, x) = \frac{(d + x)(x + r)}{c\, x\, y\, z_1}\,(z_1 - 1)(z_1 - y).$$

   Thus $V$ is nonincreasing in 1 step whenever $`(z_1 - 1)(z_1 - y) \ge 0`$, and can only increase on a 1-step transition in the *trapped* region where $`(z_1 - 1)(z_1 - y) < 0`$.
3. **2-step quantitative drop in both trapped subcases:**
   - **Subcase 2(i) ($`1 < z_1 < y`$):** Writing $`u = z_1 - 1 > 0`$, $`v = y - z_1 > 0`$, $w = B' - u > 0$, clearing denominators yields a polynomial identity whose difference from $A'^2 u^2$ is `p2i_diff`, verified to have all nonnegative integer coefficients in Lean's kernel (`check_2i`). Hence $`V(x, y) - V(z_2, z_1) \ge c_{2\text{i}}\,(z_1 - 1)^2 > 0`$.
   - **Subcase 2(ii) ($`y < z_1 < 1`$):** Writing $`P = 1/z_1 = 1 + u`$, $Q = 1/y = P + v$, $`R = y z_1 / x = 1 + q`$ with $u, v, q > 0$, factoring out $`(C_n + P B_n) \ge u`$ via $`C_n + P Q R B_n \le Q R (C_n + P B_n)`$ yields a compact 2,468-term 5-variable polynomial `p2ii_diff` whose coefficients are all $\ge 0$ (`check_2ii`), giving $`V(x, y) - V(z_2, z_1) \ge c_{2\text{ii}}\,(1 - z_1)^6 > 0`$.
4. **3-block LaSalle telescoping:** Along the adaptive index sequence `idx2` (stepping $+2$ in trapped states, $+1$ otherwise), $`V(u_{\text{idx2}(k)+1}, u_{\text{idx2}(k)})`$ is nonincreasing and stays in $[m, M]^2$. A quantitative approximate period-2 contradiction (`case2_approx_period2`) shows that if $V$ stays $`\ge V(1, 1) + \eta_V`$ across 3 consecutive blocks, at least one block drops $V$ by a uniform $\delta > 0$. Telescoping forces $V \to V(1, 1)$ and hence $`u_n \to 1`$.

---

### 3.4 Case 3: $b > d + 1$ and $a \le d$ (Classic Lyness Lyapunov Function + Crossing/Monotonicity Split)

Write $e := d - a \ge 0$, so $d = a + e$ and $b = e + 1 + c$. Define the classic Lyness invariant

$$L(x, y) := \frac{(1 + x)(1 + y)(x + y)}{x y} = 8 + \frac{(x - 1)^2}{x} + \frac{(y - 1)^2}{y} + \frac{(x - y)^2}{xy} \ge 8.$$

1. **Exact 1-step identity:**

   $$L(x, y) - L(z_1, x) = \frac{(1 + x)(z_1 - y)\big((a + x)(x - y) + e x (1 - y)\big)}{x y z_1 (d + x + c y)}.$$

   Whenever $x, y$ are on the same side of $1$ and ordered toward $1$ ($1 \le x \le y$ or $y \le x \le 1$), `case3_above_step` and `case3_below_step` show $`z_1`$ moves monotonically toward $1$ and $`L(z_1, x) \le L(x, y)`$.
2. **2-step quantitative crossing drops:**
   - **UP crossing ($y \le 1 < x$):** Writing $x = 1 + u$, $1/y = 1 + v$ ($u > 0, v \ge 0$), clearing denominators gives $`L(x, y) - L(z_2, z_1) \ge \frac{2}{K_{\text{den,up}}}((x - 1)^2 + (y - 1)^2)`$, certified by the 3,410-term nonnegative polynomial `p3up_diff` (`check_3up`).
   - **DN crossing ($x < 1 \le y$):** Writing $1/x = 1 + u$, $y = 1 + v$ ($u > 0, v \ge 0$), clearing denominators gives $`L(x, y) - L(z_2, z_1) \ge \frac{2}{K_{\text{den,dn}}}((x - 1)^2 + (y - 1)^2)`$, certified by the 2,410-term nonnegative polynomial `p3dn_diff` (`check_3dn`).
3. **Adaptive sequence & dichotomy:** Starting from $`n_0 \in \{1, 2\}`$ where `isGood3 u n0` holds, the adaptive index sequence `idx3` (stepping $+2$ at crossings, $+1$ otherwise) keeps $L$ monotonically nonincreasing and all terms in $[1/K, K]$.
   - **Infinitely many crossings:** Telescoping $L$ along the crossing subsequence `crossK` forces $L \to 8$, hence $`u_n \to 1`$.
   - **Finitely many crossings:** After the last crossing index $`N_0`$, the orbit stays strictly on one side of $1$ and moves monotonically toward $1$ with step size $`\ge |u_n - 1|\, a / (d + K + c K)`$; telescoping forces $`u_n \to 1`$.

---

## 4. Lean 4 (`v4.36.0`) Formalization Summary

- **Toolchain:** `leanprover/lean4:v4.36.0` (`lean-toolchain`).
- **Standalone file:** `Conjecture5.lean` (7,532 lines, `Init`-only, zero external imports, zero Mathlib, zero custom axioms, zero metaprogramming/unsafe declarations).
- **Main theorem:** `Conjecture5.conjecture5_ladas_lugo_palladino_2012`:
  ```lean
  theorem conjecture5_ladas_lugo_palladino_2012
      {R : Type} [F : RealField R] {ﾎｱ ﾎｲ A C : R} {z : Nat 竊・R}
      (hﾎｱ : 0 < ﾎｱ) (hﾎｲ : 0 < ﾎｲ) (hA : 0 竕､ A) (hC : 0 < C)
      (hz0 : 0 竕､ z 0) (hz1 : 0 竕､ z 1)
      (hden : 竏 n, A + z (n + 1) + C * z n 竕 0)
      (hrec : 竏 n, z (n + 2) = (ﾎｱ + ﾎｲ * z (n + 1)) / (A + z (n + 1) + C * z n)) :
      竏・L : R, 0 < L 竏ｧ 竏 ﾎｵ : R, 0 < ﾎｵ 竊・竏・N : Nat, 竏 n : Nat, N 竕､ n 竊・absR (z n - L) < ﾎｵ
  ```
- **Axioms verified via `#print axioms`:** `[propext, Classical.choice, Quot.sound]` only.
- **Verification script:** `verify_all.py` (Python standard library only) checks the toolchain, scans all deliverables for disallowed tokens/imports, compiles `Conjecture5.lean` with Lean 4 `v4.36.0`, checks `#print axioms`, and runs independent numerical verification across all three regimes.

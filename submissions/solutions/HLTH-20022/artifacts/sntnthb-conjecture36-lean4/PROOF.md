# Complete Proof and Lean 4 Formalization of Conjecture 3.6 (HLTH-20022)

## 1. Problem Identification & Source Attribution

* **Problem ID**: `HLTH-20022` — Conjecture 3.6
* **Source Paper**: Ziyad AlSharawi and A. M. Amleh, *"Harvesting and stocking in discrete-time contest competition models with open problems and conjectures"*, *Palestine Journal of Mathematics*, Vol. 5 (Special Issue 1), 2016, pp. 238–249.
* **Difference Equation — Eq. (3.9)**:
  $$x_{n+1} = x_n f(x_{n-1}) + h_n, \qquad n = 0, 1, 2, \dots,$$
  with initial values $x_{-1}, x_0 \ge 0$, nontrivial $p$-periodic stocking $h_n \ge 0$ ($h_{n+p} = h_n$, $p \ge 1$, $\sum_{j=0}^{p-1} h_j > 0$), and strict contest-competition response $f : [0,\infty) \to (0,\infty)$ satisfying:
  * **(A1')**: $f$ is continuous on $[0,\infty)$, $f(0) = b > 1$, and $f$ is strictly decreasing on $[0,\infty)$.
  * **(A2)**: $x f(x) \le M$ for all $x \ge 0$ for some bound $M > 0$.
  * **(A3')**: $x f(x)$ is strictly increasing on $(0,\infty)$.
* **Statement (Conjecture 3.6)**: Extend Theorem 3.5 (established in the paper only for small periods $p \le 3$ and partial cases) to **all** periods $p \ge 1$: Eq. (3.9) possesses a unique positive $p$-periodic solution, and this periodic solution is globally attractive for every nonnegative initial pair $(x_{-1}, x_0) \in [0,\infty)^2$.

## 2. Main Theorem & Proof Overview (Multiplicative Hexagon Metric $\Lambda$)

Represent the state at time $n$ as a pair $X_n = (x_{n-1}, x_n) \in [0,\infty)^2$, with transition map
$$T_c(u, v) = (v,\; v f(u) + c), \qquad \Phi(X) = \text{orbit}(X, p), \qquad \Psi(X) = \text{orbit}(X, 3p) = \Phi^3(X).$$

For pairs $X = (x_1, x_2), Y = (y_1, y_2) \in (0,\infty)^2$, define the multiplicative hexagon (Birkhoff-type) metric
$$\Lambda(X, Y) = \max\left\{ \frac{x_1}{y_1},\; \frac{y_1}{x_1},\; \frac{x_2}{y_2},\; \frac{y_2}{x_2},\; \frac{x_2 y_1}{y_2 x_1},\; \frac{y_2 x_1}{x_2 y_1} \right\} \ge 1,$$
with $\Lambda(X, Y) = 1 \iff X = Y$.

### Key Lemmas
1. **1-Step Nonexpansiveness (`step_nonexpansive`)**: For any $c \ge 0$ and $X, Y \in (0,\infty)^2$, letting $\lambda = \Lambda(X, Y)$, we have
   $$\Lambda(T_c(X), T_c(Y)) \le \Lambda(X, Y).$$
   In particular:
   * First ratio: $v_1 / v_2 \le \lambda$.
   * Second ratio: for $u_1 \ge u_2$, $f(u_1) \le f(u_2)$ combines with $v_1 / v_2 \le \lambda$; for $u_1 < u_2$, rewriting $v_1 f(u_1) = (v_1 / u_1)(u_1 f(u_1))$ lets $u_1 f(u_1) \le u_2 f(u_2)$ combine with $(v_1 u_2)/(v_2 u_1) \le \lambda$, giving $(v_1 f(u_1) + c)/(v_2 f(u_2) + c) \le \lambda$.
   * Cross ratio: $(v_1 f(u_1) + c) v_2 / ((v_2 f(u_2) + c) v_1) \le \lambda$.

2. **One-Step Strictness on Distinct First Coordinates (`step_strict_of_fst_ne`) & 3-Step Strict Contraction (`orbit_three_strict_contraction`, `orbit_ge_three_strict_contraction`)**:
   * **Single-step ties can occur** when $u_1 = u_2$ (indeed, `verify_conjecture36.py` observed 197 one-step ties out of 675 random trials across standard contest families).
   * However, whenever $u_1 \neq u_2$, **strict** monotonicity `(A1')` and `(A3')` force strict contraction on the active ratios; and if $X \neq Y$ in $(0,\infty)^2$, then within at most 3 steps along *any* stocking sequence $h_n \ge 0$, every ratio strictly contracts, so for all $k \ge 3$ and $X \neq Y \in (0,\infty)^2$:
     $$\Lambda(\text{orbit}(X, k), \text{orbit}(Y, k)) < \Lambda(X, Y).$$

3. **Self-Contained Existence & Uniqueness (`exists_unique_periodic_solution`)**:
   * Using AlSharawi–Amleh's trapping region $\mathcal{P} = \{(u, v) : 0 \le u, v \le B,\; v \le b u + h_{\max}\}$ where $h_{\max} = \max_{j<p} h_j > 0$ and $B = b M + b h_{\max} + h_{\max}$, intersect with $[\varepsilon, B]^2$ where $\varepsilon = h_{j_0} (\min(1, f(B)))^{3p} > 0$ for an index $j_0 < p$ with $h_{j_0} > 0$.
   * The compact closed set $K = \mathcal{P} \cap [\varepsilon, B]^2$ is $\Psi$-invariant ($\Psi(K) \subseteq K$).
   * Minimizing the continuous function $\varphi(X) = \Lambda(X, \Psi(X))$ over $K$ (using `extreme_value_2d`, proved directly from completeness via `bolzano_weierstrass_2d` without Brouwer's fixed-point theorem) gives a point $X^* \in K$.
   * If $\Psi(X^*) \neq X^*$, 3-step strict contraction ($3p \ge 3$) gives $\varphi(\Psi(X^*)) = \Lambda(\Psi(X^*), \Psi(\Psi(X^*))) < \Lambda(X^*, \Psi(X^*)) = \varphi(X^*)$, contradicting minimality. Hence $\Psi(X^*) = X^*$.
   * Since $\Psi \circ \Phi = \Phi \circ \Psi$, $\Psi(\Phi(X^*)) = \Phi(X^*)$; if $\Phi(X^*) \neq X^*$, then $\Lambda(\Psi(\Phi(X^*)), \Psi(X^*)) < \Lambda(\Phi(X^*), X^*)$, contradiction. Thus $\Phi(X^*) = X^*$, and by the same strict-contraction argument $X^*$ is the **unique** positive fixed point of $\Phi$.

4. **Global Attractivity for Arbitrary Period $p \ge 1$ (`global_attractivity_pos`, `conjecture_3_6_global_attractivity_nonneg`)**:
   * For any $(x_{-1}, x_0) \in [0,\infty)^2$, nontriviality of $h$ gives some $j_0 < p$ with $h_{j_0} > 0$, so after $m_0 = j_0 + 2$ steps the shifted state enters $(0,\infty)^2$ (`orbit_pos`).
   * Along $m \mapsto u_m = \text{orbit}(X_0, 3pm)$, $r_m = \Lambda(u_m, X^*)$ is decreasing and bounded below by $1$, converging to $r_\infty \ge 1$.
   * Compactness of $\{X : X^*_1 / r_0 \le X_1 \le r_0 X^*_1,\; X^*_2 / r_0 \le X_2 \le r_0 X^*_2\}$ extracts a convergent subsequence $u_{i_k} \to \hat{X} \in (0,\infty)^2$. Continuity of $\Lambda$ and $\Psi$ yields both $\Lambda(\hat{X}, X^*) = r_\infty$ and $\Lambda(\Psi(\hat{X}), \Psi(X^*)) = r_\infty$, forcing $\hat{X} = X^*$ and $r_\infty = 1$.
   * By 1-step nonexpansiveness along the full orbit, $d_n = \Lambda(\text{orbit}(X_0, n), \text{orbit}(X^*, n)) \to 1$, which implies $\|\text{orbit}(X_0, n) - \text{orbit}(X^*, n)\|_\infty \to 0$.

---

## 3. Sharpness Counterexample (Necessity of Strict Monotonicity `(A3')`)

If `(A3')` ($x f(x)$ strictly increasing) is weakened to weak monotonicity ($x f(x)$ merely nondecreasing), Conjecture 3.6 **fails**, even for $p = 3$:

$$f(x) = \min\!\left(4,\, \frac{2}{x}\right) = \begin{cases} 4, & 0 \le x \le \tfrac{1}{2}, \\ 2/x, & x > \tfrac{1}{2}, \end{cases} \qquad h = (3, 0, 0, 3, 0, 0, \dots).$$

* $f(0) = 4 > 1$, $f$ is continuous, positive, strictly decreasing for $x \ge 1/2$ and constant $4$ on $[0, 1/2]$, and $x f(x) = \min(4x, 2) \le 2$ is nondecreasing (flat on $[1/2, \infty)$).
* **3-cycle** starting from $(4, 2)$:
  $$(4, 2) \xrightarrow{+3} (2, 4) \xrightarrow{+0} (4, 4) \xrightarrow{+0} (4, 2).$$
* **Continuum family of distinct 6-cycles** for every $c \in [\tfrac{1}{2}, 8] \setminus \{2\}$:
  $$(2c,\; c) \xrightarrow{+3} \left(c,\; 1 + 3 = 4\right) \xrightarrow{+0} \left(4,\; \frac{8}{c}\right) \xrightarrow{+0} \left(\frac{8}{c},\; \frac{4}{c}\right) \xrightarrow{+3} \left(\frac{4}{c},\; 1 + 3 = 4\right) \xrightarrow{+0} \left(4,\; 2c\right) \xrightarrow{+0} (2c,\; c).$$
  For $c = 1$, this yields the exact rational 6-cycle $(2, 1) \to (1, 4) \to (4, 8) \to (8, 4) \to (4, 4) \to (4, 2) \to (2, 1)$, distinct from the 3-cycle $(4, 2)$.

This is formally verified in Lean 4 both over exact rationals `Q` (`sharp_Q_3cycle`, `sharp_Q_6cycle`, `sharp_Q_6cycle_ne_3cycle`, `sharp_Q_6cycle_iter`) and over an arbitrary `CompleteOrderedField R` (`sharp_R_3cycle_and_6cycle`).

---

## 4. Resolution of the Graveyard Dead End (`ChaloupeMusic`)

In `unsolvedscience.org/graveyard/`, contributor `ChaloupeMusic` logged a `numerical_instability` dead end when probing the Skellam model
$$f(x) = b \frac{1 - e^{-x}}{x} \quad (f(0) = b)$$
at high $b$ in search of a counterexample: for $x > 36.7$, IEEE 754 `float64` rounds $e^{-x}$ to $0$, so numerically $x f(x) \approx b$ collapses onto the constant-$b$ flat regime of the sharpness counterexample above, causing naive orbit iteration to drift and stall.

In exact analysis and 80-digit `Decimal` arithmetic (`verify_chaloupemusic_skellam_regime` in `verify_conjecture36.py`), $x f(x) = b(1 - e^{-x})$ remains strictly increasing for all $x > 0$. Using damped 2D Newton to locate the $p$-periodic fixed point $X^*$ to $\sim 10^{-73}$–$10^{-78}$ $L^1$ residual and evaluating $\Lambda(\Psi^m(Z_0), X^*)$ from initial states deep inside the float64 underflow zone ($x > 36.7$):

| Case | Residual $\| \Phi(X^*) - X^* \|_1$ | $\Lambda(\Psi^m(Z_0), X^*) - 1$ trace ($m = 0 \dots 5$) | Strictly decreasing? |
| :--- | :---: | :--- | :---: |
| Skellam $b=100, p=3$ | `1.000e-78` | `2.980e+0 → 2.732e+0 → 2.581e+0 → 2.384e+0 → 2.260e+0 → 2.100e+0` | `true` |
| Skellam $b=500, p=6$ | `3.500e-78` | `1.546e+2 → 1.379e+2 → 1.244e+2 → 1.134e+2 → 1.041e+2 → 9.622e+1` | `true` |
| Skellam $b=2000, p=3$ | `0.000e-73` | `7.898e+1 → 7.309e+1 → 7.041e+1 → 6.569e+1 → 6.350e+1 → 5.962e+1` | `true` |

---

## 5. Verification Summary

### A. Lean 4.36.0 Formal Proof (`Conjecture36.lean`)
* Zero external imports (no Mathlib), zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`.
* Formalized over any `CompleteOrderedField R`.
* Key proved theorems:
  * `step_nonexpansive`
  * `orbit_three_strict_contraction`, `orbit_ge_three_strict_contraction`
  * `exists_unique_periodic_solution`
  * `global_attractivity_pos`
  * `conjecture_3_6_global_attractivity_nonneg` (main theorem)
  * `sharp_Q_3cycle`, `sharp_Q_6cycle`, `sharp_Q_6cycle_ne_3cycle`, `sharp_Q_6cycle_iter`
  * `sharp_R_3cycle_and_6cycle`
* Command & output:
  ```text
  cd unsolved-science; python tools/lean_check.py ../hlth-20022-conjecture36/Conjecture36.lean
  [PASS] /c/Users/sntnt/lefttosolve/hlth-20022-conjecture36/Conjecture36.lean
     - axiom audit passed on 405 declarations: only propext, Classical.choice, Quot.sound

  1/1 Lean file(s) passed.
  ```

### B. Adversarial Numerical & Exact Rational Verifier (`verify_conjecture36.py`)
* Pure Python standard library (`decimal` at 80-digit precision, `fractions.Fraction`).
* Command & summary:
  ```text
  python hlth-20022-conjecture36/verify_conjecture36.py
  ```
  * `contraction_tests`: 675/675 trials passed across `Pielou(b=12)`, `Pielou(b=150)`, `Skellam(b=10)`, `Hassell(b=25,c=0.7)`, `TwoScale(b1=5,b2=40,K=0.2)` for periods $p \in \{1,2,3,4,5,6,7,10,12\}$ (`nonexp_violations: 0`, `strict3_violations: 0`, `one_step_ties_observed: 197`).
  * `chaloupemusic_dead_end_resolution`: all 3 high-$b$ Skellam cases passed 80-digit verification (`strict_decrease_verified: true`).
  * `sharpness_counterexample`: exact `Fraction` 3-cycle, 6-cycle, and 16 continuum rational 6-cycles passed.

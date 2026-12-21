# Resolution Report: Conjecture 4 of Ladas, Lugo, and Palladino (2012)

## 1. Target Problem and Status

- **Source Paper:** G. Ladas, G. Lugo, and F. J. Palladino, *"Open problems and conjectures on rational systems in three dimensions"*, *Sarajevo Journal of Mathematics*, Vol. 8 (21), No. 2 (2012), pp. 311–321 (DOI: `10.5644/SJM.08.2.11`).
- **Target Statement:** **Conjecture 4 (p. 314)** (also posed in Kulenović–Ladas 2001):
  Consider the general second-order rational difference equation
  $$z_{n+1} = \frac{\alpha + \beta z_n + \gamma z_{n-1}}{A + B z_n + C z_{n-1}}, \qquad n = 0, 1, 2, \dots$$
  with $\alpha, \beta, \gamma, A, B \ge 0$ and $C > 0$. Assume an equilibrium point $\bar{z} \ge 0$ (with $A + B\bar{z} + C\bar{z} > 0$) is locally asymptotically stable. Show that $\bar{z}$ is a global attractor of all positive solutions.
- **Resolution Status:** **COMPLETELY PROVED AND FORMALLY VERIFIED** in standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms).

## 2. Exact Formalized Theorem

In `Conjecture4.lean`, over any complete Archimedean ordered field with square roots (`RealField R`, capturing $\mathbb{R}$), we prove:

```lean
theorem Conjecture4.conjecture4_ladas_lugo_palladino_2012
    {α β γ A B C zbar : R}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 < C)
    (hzbar_nn : 0 ≤ zbar)
    (hden_eq : 0 < A + B * zbar + C * zbar)
    (heq_pt : zbar = (α + β * zbar + γ * zbar) / (A + B * zbar + C * zbar))
    (hlas : ∃ δ : R, 0 < δ ∧
      ∀ w : Nat → R,
        0 < w 0 → 0 < w 1 →
        absR (w 0 - zbar) < δ → absR (w 1 - zbar) < δ →
        (∀ n, w (n + 2) = (α + β * w (n + 1) + γ * w n) / (A + B * w (n + 1) + C * w n)) →
        ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absR (w n - zbar) < ε) :
    ∀ z : Nat → R,
      (∀ n, 0 < z n) →
      (∀ n, z (n + 2) = (α + β * z (n + 1) + γ * z n) / (A + B * z (n + 1) + C * z n)) →
      ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absR (z n - zbar) < ε
```

Note that `hlas` requires only topological local attractivity of positive orbits near $\bar{z}$, which is strictly weaker than local asymptotic stability (local Lyapunov stability plus local attractivity). Thus the formalized theorem is strictly stronger than Conjecture 4 as stated, with zero weakened hypotheses.

## 3. Proof Architecture

The proof decomposes the entire parameter space $(\alpha, \beta, \gamma, A, B, C, \bar{z})$ into exhaustive, non-overlapping regimes without omitting any boundary or non-hyperbolic case.

### 3.1 Zero Equilibrium ($\bar{z} = 0$, Section 4: `ZeroEquilibrium`)
When $\bar{z} = 0$, $A > 0$ and $\alpha = 0$. Local attractivity at $0$ forces $\beta + \gamma \le A$ (otherwise an explicit positive equilibrium $\bar{w} = (\beta + \gamma - A)/(B + C)$ or positive invariant ray contradicts local attractivity). For any positive solution, the envelope $M_k = \max(z_{2k}, z_{2k+1})$ is strictly decreasing unless $z_n \to 0$, and the exact upper bound handles both the hyperbolic regime $\beta + \gamma < A$ and the non-hyperbolic boundary $\beta + \gamma = A$ (using $C > 0$).

### 3.2 Normalization and Algebraic LAS Extraction ($\bar{z} > 0$, Section 5: `LASExtract`)
Setting $u_n = z_n / \bar{z} > 0$, $a = \alpha / (C\bar{z}^2)$, $b = \beta / (C\bar{z})$, $g = \gamma / (C\bar{z})$, $d = A / (C\bar{z})$, and $e = B / C$ yields the normalized equation with equilibrium $1$:

$$u_{n+1} = F(u_n, u_{n-1}) = \frac{a + b u_n + g u_{n-1}}{d + e u_n + u_{n-1}}, \qquad a + b + g = d + e + 1.$$

From topological local attractivity at $1$ alone, `extract_algebraic_las` proves by constructing explicit nearby period-2 or invariant-level-curve orbits that:
1. $d + e + g > 0$ (ruling out the pure period-2 / Lyness-like degenerate boundary $d = e = g = 0$), and
2. Either $g < d + b + 2$, or ($g = d + b + 2$ and $e > 1$).

### 3.3 Quadrants 1, 3, and 4 (Section 6: `FourCorner`)
The partial-derivative signs of $F(x, y)$ are governed by $(b - e, g - 1)$:
- **Quadrant 1 ($b \le e, g \le 1$) and Quadrant 4 ($b \ge e, g \ge 1$):** Proved via `quadrant14_converges` using a four-corner invariant-box contraction argument (`four_corner_converges`), including the non-hyperbolic period-2 boundary $g = d + b + 2, e > 1$ via a cubic-order contraction bound.
- **Quadrant 3 ($b < e, g > 1$):** Proved via `quadrant3_converges`. Here $F$ is decreasing in $x$ and increasing in $y$. Every positive orbit is shown to be bounded above and below by an explicitly constructed invariant box $[m_0, M_0]$ (handling the boundary $a = b = 0$ separately via a descending envelope), after which `four_corner_converges` drives $[m_k, M_k] \to \{1\}$.

### 3.4 Quadrant 2 Subcase II.1 ($b > e, g < 1, a > d$, Section 7: `Quadrant2Sub1`)
This is the classical Lyness-type oscillatory regime where standard box-contraction fails. We introduce the parametric Lyness functional
$$V(r, s, x, y) = \frac{(x + r)(y + r)(s + x + y)}{x y}$$
with $r = (b - e) / (1 - g) > 0$ and $s = (a - d) / (1 - g) > 0$ (satisfying $r + s = 1$).
- We prove $V(r, s, x, y) - V(r, s, 1, 1) \ge (x - 1)^2 / x + (y - 1)^2 / y$ via an exact sum-of-squares algebraic identity verified by the `DensePoly4` engine.
- At every step, $V$ is monotone in the convex-combination parameter $\lambda$ linking $F(x, y)$ to the exact Lyness map, yielding either a 1-step decrease or a certified 2-step decrease (`p_2i`, `p_2ii`, verified via kernel reduction `ok4 ... = true := rfl`).
- A uniform period-2 elimination lemma (`quadrant2_sub1_approx_period2`) combined with a 3-block telescoping LaSalle argument proves $V(u_{t_j+1}, u_{t_j}) \to V(1, 1)$ and hence $u_n \to 1$.

### 3.5 Quadrant 2 Subcase II.2 ($b > e, g < 1, a \le d$, Section 8: `Quadrant2Sub2`)
When $a \le d$, we use the classic Lyness functional
$$L(x, y) = \frac{(1 + x)(1 + y)(x + y)}{x y},$$
satisfying the exact identity $x y (L(x, y) - L(1, 1)) = y(x - 1)^2 + x(y - 1)^2 + (x - y)^2$.
- Using quasiconvexity of $L$ along the 1-step convex combination, we prove that every UP crossing ($y \le 1 < x$) and every DN crossing ($x < 1 \le y$) produces a strictly positive quadratic 2-step drop in $L$, certified by four 4-variable positive-orthant polynomial certificates (`p_up_a`, `p_up_b`, `p_dn_a`, `p_dn_b`, verified via `ok4 ... = true := rfl`) together with a direct 2-step sum bound when $z_1$ lies between $1$ and $x$.
- A 4-state crossing/monotone machine (`quadrant2_sub2_converges`) shows that either crossings occur infinitely often (forcing $L \to L(1, 1)$ and hence $u_n \to 1$), or the orbit is eventually strictly monotone on one side of $1$ (in which case monotone convergence and the equilibrium equation force $u_n \to 1$).

## 4. Formalization & Verification Summary

- **File:** `Conjecture4.lean` (`11,258` lines, standalone pure Lean 4 `v4.36.0`, `Init`-only, zero external imports).
- **Polynomial Certification Engine:** Two verified pure-Lean polynomial engines (`SPoly` for exact ring identities and `DensePoly4` for 4-variable positive-orthant nonnegativity certificates). All 6 multivariate certificates (`check_up_a`, `check_up_b`, `check_dn_a`, `check_dn_b`, `check_2i`, `check_2ii`) are verified by pure kernel reduction (`rfl`).
- **Axiom Audit:** `#print axioms Conjecture4.conjecture4_ladas_lugo_palladino_2012` depends exclusively on `[propext, Classical.choice, Quot.sound]`.
- **Independent Verification:** `verify_all.py` (Python 3 stdlib-only) verifies the toolchain, static cleanliness, numerical convergence across all 11 representative parameter regimes (zero equilibrium, Quadrants 1–4, non-hyperbolic boundaries, and general $\bar{z} > 0$), full Lean 4 compilation, and the `#print axioms` output.

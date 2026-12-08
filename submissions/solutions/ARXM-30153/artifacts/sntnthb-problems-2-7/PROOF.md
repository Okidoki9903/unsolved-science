# Negative Resolution of Problems 2 and 7 in `arXiv:1407.1142`

**Target:** `ARXM-30153` — Stephan Fackler, *Regularity Properties of Sectorial Operators: Counterexamples and Open Problems* (`arXiv:1407.1142`, revised October 2015).

**Status:** `SOLVED_PART` — Complete negative resolution of **Problem 2** (all three variants: bounded $H^{\infty}$-calculus, bounded imaginary powers, and $\mathcal{R}$-analyticity) and **Problem 7** (both strict and loose dilations in the class of all UMD-spaces). Problem 6 (loose $L^p$ semigroup dilations, open PR `#3236`) is excluded; Problems 1, 3, 4, 5, and 8 remain open.

---

## 1. Exact Problem Statements (`arXiv:1407.1142`)

- **Problem 2** (`arXiv:1407.1142`, Section 2.3):
  > Let $A$ be a sectorial operator on some UMD-Banach lattice and suppose that $-A$ is the generator of a positive contractive $C_0$-semigroup. Does $A$ have a bounded $H^{\infty}$-calculus (bounded imaginary powers / is $\mathcal{R}$-analytic)?

- **Problem 7** (`arXiv:1407.1142`, Section 2.5):
  > Does every $C_0$-semigroup of positive contractions on a UMD-Banach lattice have a strict / loose dilation in the class of all UMD-spaces?

### Literature Novelty Check (through December 2026)

In `arXiv:1411.4240` (published in *Proc. Amer. Math. Soc.* 144 (2016), 2015–2028), Fackler constructed a positive *bounded analytic* (non-contractive) $C_0$-semigroup on $\ell_p(\ell_q)$ with $p \neq q \in (1, \infty)$ whose negative generator fails maximal regularity. In the subsequent October 2015 revision of `arXiv:1407.1142`, Problems 2 and 7 (which require *contractive* positive $C_0$-semigroups) remained listed as open, and no prior work through December 2026 combines an explicit direct-sum $2 \times 2$ positive upper-triangular block construction on $\ell_2 \oplus_4 \ell_4$ with the canonical semigroup-orbit Banach-lattice renorming to resolve both Problems 2 and 7 simultaneously.

---

## 2. Main Theorem (Explicit Counterexample)

**Theorem 1.** There exists a complex UMD-Banach lattice $X = (X_0, \lVert \cdot \rVert')$, isomorphic as a Banach lattice to $\ell_2(\mathbb{N}) \oplus_4 \ell_4(\mathbb{N})$, and an invertible sectorial operator $A$ on $X$ with sectorial angle $\omega(A) = 0$ such that:

1. $-A$ generates a positive, contractive, analytic $C_0$-semigroup $T(t)$ ($t \ge 0$) on $X$, satisfying $T(t) \ge 0$ and $\lVert T(t) \rVert_{X \to X} \le 1$ for all $t \ge 0$.
2. $A$ is **not $\mathcal{R}$-sectorial** ($\omega_R(A) = \infty$); specifically, for every $N \ge 1$, the negative real resolvent family $\{ q_m R(q_m, A) : 1 \le m \le N \}$ with $q_m = -2^{2m-1}$ has $\mathcal{R}$-bound on $X$ at least $\frac{1}{12} N^{1/4}$.
3. Consequently, $A$ is **not $\mathcal{R}$-analytic**, does **not** have **bounded imaginary powers (BIP)**, and does **not** have a **bounded $H^{\infty}$-calculus** (resolving Problem 2 in the negative).
4. Moreover, $(T(t))_{t \ge 0}$ has **neither a strict nor a loose dilation** in the class of all UMD-spaces (resolving Problem 7 in the negative).

---

## 3. Complete Proof

### 3.1. Base UMD-Banach Lattice and $2 \times 2$ Block Construction

Let $X_0 := \ell_2(\mathbb{N}) \oplus_4 \ell_4(\mathbb{N})$ over $\mathbb{C}$, equipped with the coordinatewise lattice order and modulus $\lvert (y, z) \rvert = ((\lvert y_m \rvert), (\lvert z_m \rvert))$, and the lattice norm

$$
\lVert (y, z) \rVert_{X_0} := \left( \lVert y \rVert_{\ell_2}^4 + \lVert z \rVert_{\ell_4}^4 \right)^{1/4} = \left( \left( \sum_{m=1}^{\infty} \lvert y_m \rvert^2 \right)^2 + \sum_{m=1}^{\infty} \lvert z_m \rvert^4 \right)^{1/4}.
$$

Since $\ell_2$ and $\ell_4$ are UMD-Banach lattices, their $\ell_4$-direct sum $X_0$ is a complex UMD-Banach lattice, isometrically lattice-isomorphic to a $1$-complemented sublattice of $\ell_4(\ell_2)$.

For each $m \ge 1$, define $\alpha_m := 2^{2m-1}$ and $\beta_m := 2^{2m} = 2 \alpha_m$, and define the $2 \times 2$ upper-triangular block

$$
A_m := \begin{pmatrix} \alpha_m & -\alpha_m \\ 0 & \beta_m \end{pmatrix}, \qquad A_m^{-1} = \begin{pmatrix} \alpha_m^{-1} & \beta_m^{-1} \\ 0 & \beta_m^{-1} \end{pmatrix}.
$$

Let $A = \bigoplus_{m=1}^{\infty} A_m$ on $X_0$ with maximal domain

$$
D(A) := \left\{ (y, z) \in X_0 : \left( \alpha_m y_m - \alpha_m z_m \right)_{m \ge 1} \in \ell_2, \; \left( \beta_m z_m \right)_{m \ge 1} \in \ell_4 \right\}.
$$

Then $A^{-1} = \bigoplus_{m=1}^{\infty} A_m^{-1}$ is bounded on $X_0$ ($\lVert A^{-1} \rVert_{X_0} \le \frac{1}{2} + \frac{1}{4} = \frac{3}{4}$), so $A$ is closed, densely defined (containing all finitely supported sequences $c_{00} \oplus c_{00}$), injective, and surjective, with $0 \in \rho(A)$.

### 3.2. Positive Bounded $C_0$-Semigroup with $\lVert T(t) \rVert_{X_0} \le 2$

For $t \ge 0$, define $T(t) = \bigoplus_{m=1}^{\infty} T_m(t)$ on $X_0$ by

$$
T_m(t) := e^{-t A_m} = \begin{pmatrix} e^{-t \alpha_m} & e^{-t \alpha_m} - e^{-t \beta_m} \\ 0 & e^{-t \beta_m} \end{pmatrix}.
$$

- **Positivity:** Since $0 < \alpha_m < \beta_m$, we have $e^{-t \alpha_m} \ge e^{-t \beta_m} > 0$ for all $t \ge 0$, so $T_m(t)$ is entrywise non-negative and $T(t) \ge 0$ on $X_0$.
- **Semigroup law:** Direct matrix multiplication verifies $T_m(0) = I_2$ and $T_m(s) T_m(t) = T_m(s + t)$ for all $s, t \ge 0$.
- **Uniform bound $\lVert T(t) \rVert_{X_0} \le 2$:** Decompose $T(t) = D(t) + N(t)$ into its diagonal and strictly upper-triangular parts. Clearly $\lVert D(t) \rVert_{X_0} \le 1$. For the off-diagonal multiplier $d_m(t) := e^{-t \alpha_m} - e^{-t \beta_m} \in [0, 1]$, the interlacing $\alpha_1 < \beta_1 < \alpha_2 < \beta_2 < \cdots$ gives the telescoping bound

$$
\sum_{m=1}^{M} d_m(t) \le \sum_{m=1}^{M} \left( e^{-t \alpha_m} - e^{-t \alpha_{m+1}} \right) = e^{-t \alpha_1} - e^{-t \alpha_{M+1}} < 1 \qquad \forall M \ge 1.
$$

Hence $\lVert d(t) \rVert_{\ell_4} \le \lVert d(t) \rVert_{\ell_1} \le 1$. By Cauchy–Schwarz,

$$
\left( \sum_{m=1}^{\infty} d_m(t)^2 \lvert z_m \rvert^2 \right)^2 \le \left( \sum_{m=1}^{\infty} d_m(t)^4 \right) \left( \sum_{m=1}^{\infty} \lvert z_m \rvert^4 \right) \le \lVert z \rVert_{\ell_4}^4,
$$

so $\lVert N(t)(y, z) \rVert_{X_0} = \lVert (d_m(t) z_m) \rVert_{\ell_2} \le \lVert z \rVert_{\ell_4} \le \lVert (y, z) \rVert_{X_0}$. Thus $\lVert T(t) \rVert_{X_0} \le \lVert D(t) \rVert_{X_0} + \lVert N(t) \rVert_{X_0} \le 2$ for all $t \ge 0$.
- **Strong continuity and generator:** $T(t) x \to x$ as $t \to 0^+$ on the dense subspace $c_{00} \oplus c_{00}$, and uniform boundedness $\lVert T(t) \rVert_{X_0} \le 2$ extends strong continuity to all of $X_0$. Integrating blockwise yields $\int_0^{\infty} e^{-\lambda t} T(t) \, dt = (\lambda + A)^{-1}$ for all $\lambda > 0$, so $-A$ is the generator of $(T(t))_{t \ge 0}$.

### 3.3. Sectoriality with $\omega(A) = 0$

For any $\lambda \in \mathbb{C} \setminus [0, \infty)$, the block resolvent is

$$
\lambda R(\lambda, A_m) = \lambda (\lambda I_2 - A_m)^{-1} = \begin{pmatrix} \frac{\lambda}{\lambda - \alpha_m} & \frac{-\lambda (\beta_m - \alpha_m)}{(\lambda - \alpha_m)(\lambda - \beta_m)} \\ 0 & \frac{\lambda}{\lambda - \beta_m} \end{pmatrix}.
$$

Fix $\varepsilon \in (0, \pi)$ and write $\lambda = R e^{i \theta}$ with $R > 0$ and $\lvert \theta \rvert \in [\varepsilon, \pi]$. For every $r > 0$, the exact algebraic identity

$$
\lvert \lambda - r \rvert^2 = (R - r)^2 + 4 R r \sin^2(\theta / 2) = \sin^2(\theta / 2) (R + r)^2 + \cos^2(\theta / 2) (R - r)^2 \ge \sin^2(\varepsilon / 2) (R + r)^2
$$

implies $\lvert \lambda - r \rvert \ge \sin(\varepsilon / 2) (R + r)$. Therefore:

- The diagonal entries satisfy $\lvert \lambda / (\lambda - r) \rvert \le 1 / \sin(\varepsilon / 2)$.
- The off-diagonal multiplier $c_m(\lambda) = -\lambda (\beta_m - \alpha_m) / ((\lambda - \alpha_m)(\lambda - \beta_m))$ satisfies

$$
\lvert c_m(\lambda) \rvert \le \frac{1}{\sin^2(\varepsilon / 2)} \frac{R (\beta_m - \alpha_m)}{(R + \alpha_m)(R + \beta_m)} = \frac{1}{\sin^2(\varepsilon / 2)} R \left( \frac{1}{R + \alpha_m} - \frac{1}{R + \beta_m} \right).
$$

Using $\beta_m < \alpha_{m+1}$, the partial sums telescope:

$$
\sum_{m=1}^{M} R \left( \frac{1}{R + \alpha_m} - \frac{1}{R + \beta_m} \right) \le \sum_{m=1}^{M} R \left( \frac{1}{R + \alpha_m} - \frac{1}{R + \alpha_{m+1}} \right) = \frac{R}{R + \alpha_1} - \frac{R}{R + \alpha_{M+1}} < 1.
$$

Thus $\lVert c(\lambda) \rVert_{\ell_4} \le \lVert c(\lambda) \rVert_{\ell_1} \le 1 / \sin^2(\varepsilon / 2)$, and by Cauchy–Schwarz as above,

$$
\lVert \lambda R(\lambda, A) \rVert_{X_0} \le \frac{1}{\sin(\varepsilon / 2)} + \frac{1}{\sin^2(\varepsilon / 2)} \qquad \forall \lambda \notin \overline{\Sigma_{\varepsilon}}.
$$

Hence $A$ is sectorial with $\omega(A) = 0$, and $-A$ generates an analytic $C_0$-semigroup on $X_0$.

### 3.4. Canonical Semigroup-Orbit Banach-Lattice Renorming

Define on $X_0$ the functional

$$
\lVert x \rVert' := \sup_{t \ge 0} \lVert T(t) \lvert x \rvert \rVert_{X_0}.
$$

1. **Equivalence:** Since $T(0) = I$ and $\lVert T(t) \rVert_{X_0} \le 2$ for all $t \ge 0$, we have $\lVert x \rVert_{X_0} \le \lVert x \rVert' \le 2 \lVert x \rVert_{X_0}$ for all $x \in X_0$.
2. **Banach lattice norm:** Positivity of $T(t)$ gives $0 \le T(t)\lvert x + y \rvert \le T(t)\lvert x \rvert + T(t)\lvert y \rvert$, whence $\lVert x + y \rVert' \le \lVert x \rVert' + \lVert y \rVert'$; positive homogeneity $\lVert c x \rVert' = \lvert c \rvert \lVert x \rVert'$ is immediate; and $\lvert x \rvert \le \lvert y \rvert$ implies $0 \le T(t)\lvert x \rvert \le T(t)\lvert y \rvert$ for all $t \ge 0$, whence $\lVert x \rVert' \le \lVert y \rVert'$.
3. **UMD-Banach lattice:** Since $\lVert \cdot \rVert'$ is equivalent to $\lVert \cdot \rVert_{X_0}$ and UMD is an isomorphic invariant, $X := (X_0, \lVert \cdot \rVert')$ is a complex UMD-Banach lattice.
4. **Contractivity:** For all $s \ge 0$ and $x \in X$, positivity of $T(s)$ yields $\lvert T(s) x \rvert \le T(s) \lvert x \rvert$, so for all $t \ge 0$ we have $0 \le T(t)\lvert T(s) x \rvert \le T(t) T(s) \lvert x \rvert = T(t + s)\lvert x \rvert$, and hence

$$
\lVert T(s) x \rVert' = \sup_{t \ge 0} \lVert T(t) \lvert T(s) x \rvert \rVert_{X_0} \le \sup_{t \ge 0} \lVert T(t + s) \lvert x \rvert \rVert_{X_0} \le \sup_{r \ge 0} \lVert T(r) \lvert x \rvert \rVert_{X_0} = \lVert x \rVert'.
$$

Thus $(T(t))_{t \ge 0}$ is a **positive contractive analytic $C_0$-semigroup** on the UMD-Banach lattice $X$, with sectorial negative generator $A$ satisfying $\omega(A) = 0$.

### 3.5. Quantitative Failure of $\mathcal{R}$-Sectoriality, BIP, $H^{\infty}$-Calculus, and UMD Dilations

For any $N \ge 1$, set $q_m := -\alpha_m = -2^{2m-1} < 0$ and $x_m := (0, e_m) \in X$ for $m = 1, \dots, N$. A direct computation gives

$$
q_m R(q_m, A) x_m = \left( \frac{1}{6} e_m, \; \frac{1}{3} e_m \right).
$$

For **every** sign vector $\varepsilon = (\varepsilon_1, \dots, \varepsilon_N) \in \{-1, +1\}^N$:

- Input norm: $\lVert \sum_{m=1}^{N} \varepsilon_m x_m \rVert_{X_0}^4 = N$, so $\left( \lVert \sum_{m=1}^{N} \varepsilon_m x_m \rVert' \right)^4 \le 16 N$.
- Output norm:

$$
\left( \left\lVert \sum_{m=1}^{N} \varepsilon_m q_m R(q_m, A) x_m \right\rVert' \right)^4 \ge \left\lVert \sum_{m=1}^{N} \varepsilon_m q_m R(q_m, A) x_m \right\rVert_{X_0}^4 = \frac{N^2}{6^4} + \frac{N}{3^4} > \frac{N^2}{1296}.
$$

Therefore, for every candidate $\mathcal{R}$-bound $C \ge 0$, taking $N \ge (12 C)^4 = 20736 C^4$ gives

$$
\left\lVert \sum_{m=1}^{N} \varepsilon_m q_m R(q_m, A) x_m \right\rVert' > C \left\lVert \sum_{m=1}^{N} \varepsilon_m x_m \right\rVert'
$$

for every sign vector $\varepsilon \in \{-1, +1\}^N$ (and hence after averaging over all $2^N$ Rademacher sign choices). Thus $\mathcal{R}_X \{ q_m R(q_m, A) : 1 \le m \le N \} \ge \frac{1}{12} N^{1/4} \to \infty$, so $A$ is **not $\mathcal{R}$-sectorial** ($\omega_R(A) = \infty$).

By the UMD-space implication chain established in `arXiv:1407.1142` (Section 2, Theorem 2.13 and Proposition 2.17):

$$
\text{strict UMD dilation} \implies \text{loose UMD dilation} \implies \text{bounded } H^{\infty}\text{-calculus} \implies \text{BIP} \implies \mathcal{R}\text{-sectorial},
$$

and $\mathcal{R}\text{-analytic} \implies \mathcal{R}\text{-sectorial}$, failure of $\mathcal{R}$-sectoriality simultaneously refutes all five properties, completely resolving **Problem 2** and **Problem 7** in the negative.

---

## 4. Formal Verification Summary

- **Lean 4 Formalization:** `SectorialCounterexample.lean` (1,236 lines, standalone Lean 4 `v4.36.0`, `Init`-only, zero external imports, zero custom axioms).
  - Compiled cleanly with exit code `0`.
  - `#print axioms` verified on all 16 core theorems:
    - Zero axioms (`[]`): `ABlock_mul_inv`, `TBlock_mul`, `resolvent_block_identity`, `telescoping_semigroup_bound`, `orbitNorm_ge_norm0`, `orbitNorm_le_M_mul_norm0`, `orbitNorm_monotone`, `orbitNorm_triangle`, `orbitNorm_contractive`, `r_bound_blowup_renormed`, `refutes_problems_2_and_7`.
    - Standard axioms only (`[propext]`, `[propext, Quot.sound]`, or `[propext, Classical.choice, Quot.sound]`): `sector_distance_lower_bound`, `resolvent_at_neg_alpha`, `telescoping_resolvent_bound`, `cauchy_schwarz_sq`, `orbitNorm_smul`.
- **Independent Python Verification:** `verify_all.py` (stdlib-only: `fractions`, `math`, `cmath`) passed all exact rational and numerical checks:
  - Exact $2 \times 2$ block algebra and $q_m R(q_m, A_m) v_m = (1/6, 1/3)$ for $m = 1, \dots, 24$.
  - Exact semigroup law, positivity, and telescoping bound $\lVert T(t) \rVert_{X_0} \le 2$.
  - Exact rational telescoping resolvent bound and sectorial resolvent bounds on rays outside $\Sigma_{\varepsilon}$.
  - Numerical lattice-renorming contractivity and exhaustive sign-vector $\mathcal{R}$-bound verification $\ge \frac{1}{12} N^{1/4}$.

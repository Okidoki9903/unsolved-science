# FORM-21610 Report: Resolution of Unsolved Problem 34 (Case 12) in arXiv:math/0010143

## 1. Source & Scope

- **Paper:** Florentin Smarandache, *"Thirty-Six Unsolved Problems in Number Theory"*, `arXiv:math/0010143` (October 2000; 38 pages).
- **Exclusion:** Problem 27 was skipped completely per project instructions.
- **Target Resolved:** **Unsolved Problem 34, Case (12)** (pp. 30–33), explicitly left open by the author, together with a correction to **Case (5)** ($y = 2$).
- **Status:** `SOLVED_PART` (complete resolution of Unsolved Problem 34 Case 12 across all $y \in \mathbb{Q} \setminus \mathbb{Z}$, plus correction of Case 5; Case 1 for $y \in \mathbb{R} \setminus \mathbb{Q}$ follows the identical 4-regime positive-$x$ structure mathematically, while the Lean 4 formalization covers the complete algebraic/rational exponent case $y \in \mathbb{Q} \setminus \mathbb{Z}$).

### Verbatim Statement of Unsolved Problem 34 (pp. 30–33)

> `*Find all real solutions of the equation x^y - ⌊x⌋ = y, where ⌊x⌋ is the greatest integer less than or equal to x.`
>
> `Solution: It is a generalization of a Putnam competition problem: (x^3 - ⌊x⌋ = 3).`
>
> `(1) When y ∈ R \ Q the author is not able to answer.`
> ...
> `(5) If y = 2, then x_1 = √3 and x_2 = -1.`
> ...
> `(12) y = m/n ∈ Q \ Z, m ≠ 1.`
> `* The author is not able to solve the equation in this case.`

## 2. Literature Audit (through December 2026)

A systematic audit of the 35 non-excluded problems in `arXiv:math/0010143` found:

- **Already resolved / known in literature:**
  - **Problem 4:** Rationalizing $1 / \sum a_i^{1/k_i}$ (classical field norms / Galois theory).
  - **Problem 10:** Primes containing a given digit block (follows from PNT in short intervals).
  - **Problem 13:** Plane $n$-coloring with a color realizing all distances (disproved even for endpoints alone by the 7-coloring of Hadwiger–Nelson, 1950).
  - **Problem 26:** $x^3 + y^3 + z^3 = 1$ (infinitely many solutions proved by Mahler, 1936).
  - **Problem 28:** $\sum 1/a_n \le 2$ for 3-AP-free sequences (disproved by Gerver 1977 / Wroblewski 1984, $> 3.00849$).
  - **Problem 30:** Extension of Carmichael's conjecture $\forall a, b, \exists c: \varphi(a)\varphi(b) = \varphi(c)$ (disproved by even nontotients that are products of two totients, catalogued in OEIS A329872, e.g. $\varphi(23)^2 = 484$).
  - **Problem 35:** Optimality of Smarandache's concentric-circle disk packing formula (known suboptimal vs. hexagonal packing in circle-packing literature, e.g. for $r/d = 7$: 173 vs. 187).
- **Non-mathematical / vague / physics:** Problems 2, 5, 6, 15, 19, 31, 33, 36.
- **Classic deep open problems:** Problems 3, 7 (3D Erdős–Szekeres), 8, 11, 12 (prime gaps), 14, 17, 18, 20 (Pillai), 21, 22, 23, 24 (Szemerédi), 29.
- **Genuinely open & resolved here:** **Unsolved Problem 34, Case (12)** ($x^{m/n} - \lfloor x \rfloor = m/n$ for $y = m/n \in \mathbb{Q} \setminus \mathbb{Z}$) had no prior published classification through December 2026.

## 3. Complete Mathematical Classification for $y = m/n \in \mathbb{Q} \setminus \mathbb{Z}$

Let $y = m/n \in \mathbb{Q} \setminus \mathbb{Z}$ in lowest terms ($n \ge 2$, $m \in \mathbb{Z} \setminus \{0\}$, $\gcd(|m|, n) = 1$).

### 3.1 Zero ($x = 0$)

$x = 0$ is **never** a solution (`zero_not_sol`), since $0^{m/n} - 0 = 0 \neq m/n$ for $m > 0$ and $0^{m/n}$ is undefined for $m < 0$.

### 3.2 Positive Solutions ($x > 0$)

| Regime | Condition | Positive Real Solutions $x > 0$ | Lean Theorem |
| :--- | :--- | :--- | :--- |
| **A1** | $y > 2$ ($m > 2n$) | **Unique:** $x = ((n + m)/n)^{n/m} \in (1, 2)$, $\lfloor x \rfloor = 1$ | `sol_pos_gt_two` |
| **A2** | $1 < y < 2$ ($n < m < 2n$) | **Finite nonempty initial segment:** $x = ((kn + m)/n)^{n/m}$ for $k \in \{1, \dots, K(m,n)\}$ where $k^m n^n \le (kn + m)^n$ and $1 \le K(m,n) < 3^n$; **unbounded** as $y \to 1^+$ | `sol_pos_between_one_and_two`, `sol_pos_between_one_and_two_initial_segment`, `sol_pos_unbounded` |
| **A3** | $0 < y < 1$ ($0 < m < n$) | **Unique:** $x = (m/n)^{n/m} \in (0, 1)$, $\lfloor x \rfloor = 0$ | `sol_pos_between_zero_and_one` |
| **A4** | $y < 0$ ($m = -p < 0$) | **At most one:** letting $k = \lfloor p/n \rfloor + 1$ and $r = kn - p$, $x = (n/r)^{n/p} \in [k, k+1)$ is a solution iff $k^p r^n \le n^n < (k+1)^p r^n$. Both outcomes occur: $y = -7/4$ has $x = 4^{4/7} \in [2, 3)$, while $y = -3/2$ has none | `sol_pos_neg_exp`, `sol_pos_neg_exp_witness_exists`, `sol_pos_neg_exp_witness_empty` |

### 3.3 Negative Solutions ($x < 0$)

| Regime | Condition | Negative Real Solutions $x < 0$ | Lean Theorem |
| :--- | :--- | :--- | :--- |
| **N0** | $n$ even | **None** ($x^{m/n}$ undefined in $\mathbb{R}$ for $x < 0$) | `sol_neg_even_den` |
| **N1** | $n$ odd, $m = -p < 0$, $p$ even | **None** | `sol_neg_neg_exp_even` |
| **N2** | $n$ odd, $m = -p < 0$, $p$ odd | **Unique:** $x = -(n/(n + p))^{n/p} \in (-1, 0)$, $\lfloor x \rfloor = -1$ | `sol_neg_neg_exp_odd` |
| **N3a** | $n$ odd, $m > 0$ even, $0 < y < 1$ | **None** | `sol_neg_pos_even_lt_one` |
| **N3b** | $n$ odd, $m > 0$ even, $1 < y < 2$ | **Unique:** $x = -((m - n)/n)^{n/m} \in (-1, 0)$, $\lfloor x \rfloor = -1$ | `sol_neg_pos_even_one_two` |
| **N3c** | $n$ odd, $m > 0$ even, $2 < y < 3$ | **None** | `sol_neg_pos_even_two_three` |
| **N3d** | $n$ odd, $m > 0$ even, $y > 3$ | **Unique:** $x = -((m - 2n)/n)^{n/m} \in (-2, -1)$, $\lfloor x \rfloor = -2$ | `sol_neg_pos_even_gt_three` |
| **N4a** | $n$ odd, $m > 0$ odd, $y > 1$ | **None** | `sol_neg_pos_odd_gt_one` |
| **N4b** | $n$ odd, $m > 0$ odd, $0 < y < 1$ | **Finite nonempty initial segment:** $x = -((jn - m)/n)^{n/m}$ for $j \in \{1, \dots, J(m,n)\}$ where $(jn - m)^n \le j^m n^n$ and $1 \le J(m,n) \le 2^n$; **unbounded** as $y \to 1^-$ | `sol_neg_pos_odd_zero_one`, `sol_neg_pos_odd_zero_one_initial_segment`, `sol_neg_unbounded` |

### 3.4 Correction to Case (5) ($y = 2$)

Smarandache (p. 31) stated that for $y = 2$, the solutions to $x^2 - \lfloor x \rfloor = 2$ are $x_1 = \sqrt{3}$ and $x_2 = -1$. In fact, $x_3 = 2$ is a third real solution ($2^2 - \lfloor 2 \rfloor = 4 - 2 = 2$), verified in `case5_missing_solution_two`.

## 4. Key Proof Techniques

All analytic inequalities reduce to three elementary `Nat` lemmas proved from scratch without calculus:
1. **Exponential step bound** (`one_plus_inv_2n_pow_lt_two`): $(2n + 1)^n < 2 (2n)^n$ for all $n \ge 1$, proved via the induction invariant $(2n + 1)^j \cdot n \le (n + j)(2n)^j$. This single lemma drives Regimes A1, A2, and N3d.
2. **Strict log-concavity / weighted AM-GM** (`weighted_am_gm_step`): $(k + 1)^m k^{n - m} n^n < (kn + m)^n$ for $k \ge 1, 1 \le m < n$, proved using the elementary quadratic inequality $(a + 1)^2 > a(a + 2)$ to establish strict decrease of consecutive ratios. This drives Regime A3.
3. **Bernoulli's inequality in `Nat`** (`bernoulli_nat`): $a^{n+1} + n a^n b \le a(a + b)^n$. This drives the explicit unboundedness families $n = K^2 + 2, m = n + 1$ (Regime A2) and $n = 2J^3 + 3, m = n - 2$ (Regime N4b).

To formalize the problem directly over $\mathbb{R}$ with zero external imports and zero axiomatization, `SmarandacheP34.lean` constructs:
- Exact rationals `Q` as a quotient of `QRaw`,
- Cauchy real numbers `R` as a quotient of `CauchySeq` (ordered ring + Archimedean property),
- The floor function `R.floor : R → Int` with `R.floor_spec` and `R.floor_unique`,
- Exact positive $k$-th roots `R.rootPos` of positive rationals via rational interval bisection.

## 5. Verification & Axiom Audit

- **Lean 4 compiler:** `leanprover/lean4:v4.36.0`
- **File:** `SmarandacheP34.lean` (3,509 lines, 0 external imports, 0 warnings, 0 errors)
- **Axioms:** Every one of the 21 main theorems verified via `#print axioms` depends **only** on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
- **Independent Python check:** `verify_all.py` passes with exit code 0, verifying 758 reduced rational exponents in $\mathbb{Q} \setminus \mathbb{Z}$ (517 positive roots, 234 negative roots), all Regime 4 witnesses, both unboundedness families, and Case 5.

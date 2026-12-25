# Technical Report: Resolution of Conjecture 7 (Ladas–Lugo–Palladino, 2012)

## 1. Target Problem & Prior Literature Audit

- **Source Paper:** G. Ladas, G. Lugo, and F. J. Palladino, *"Open problems and conjectures on rational systems in three dimensions"*, *Sarajevo Journal of Mathematics*, Vol. 8 (21), No. 2 (2012), pp. 311–321 (DOI: `10.5644/SJM.08.2.11`).
- **Resolved Conjecture:** **Conjecture 7** (p. 315; Camouzis–Ladas 2007 Special Case #70):
  For the third-order rational difference equation

  $$z_{n+1} = \frac{\alpha + z_n}{C z_{n-1} + z_{n-2}}, \qquad n = 0, 1, 2, \dots$$

  with positive parameters $`\alpha, C > 0`$ and nonnegative initial conditions such that the denominators are never zero, show that there exist unbounded solutions in some range of the parameters.

- **Literature Audit (through December 2026):**
  - Conjecture 1 was proved in Section 3 of Ladas–Lugo–Palladino (2012).
  - Conjecture 3 was resolved on Preprints.org (Nov 2026, R. Zeraoulia).
  - Conjecture 4, Conjecture 5, Conjecture 6(a), and Conjecture 8 are on the exclusion list (previously resolved or attempted).
  - Conjecture 6(b) (critical period-six convergence at $`\alpha C^2 = 1`$) was resolved on Preprints.org (June 2026, R. Zeraoulia).
  - **Conjecture 7** (existence of unbounded solutions for positive $`\alpha, C > 0`$) remained open through December 2026; only the degenerate boundary case $`\alpha C^2 = 0`$ had been settled in Lugo–Palladino (2009).

## 2. Mathematical Proof Architecture

Over any Archimedean linearly ordered field $`K`$ (including $`\mathbb{R}`$ and $`\mathbb{Q}`$), let $`\alpha, C \in K`$ satisfy

$$C \ge 12, \qquad 0 < \alpha C^4 \le \frac{1}{10000},$$

and set $`\lambda := \alpha C^2 \in (0, 10^{-6}]`$.

### Step 1: Normalization and Exact Ratio Invariant

Scaling $`y_n := C z_n`$ transforms Eq. (11) into

$$y_{n+3} = \frac{\lambda + C y_{n+2}}{C y_{n+1} + y_n}.$$

Define the three-term ratio $`R_n := \frac{y_{n+2} y_n}{y_{n+1}}`$ for all $`n \in \mathbb{N}`$. A direct algebraic calculation gives the exact one-step recurrence

$$R_{n+1} = \frac{\lambda + C y_{n+2}}{R_n + C y_{n+2}}, \qquad y_{n+3} y_n = R_n R_{n+1}.$$

Consequently, whenever $`\lambda < R_0 < 1`$, the open interval $`(\lambda, 1)`$ is positively invariant for $`(R_n)_{n \ge 0}`$, and every $`k \in \mathbb{N}`$ satisfies:

1. $`\lambda < R_k R_{k+1} < \min(1, \lambda + C y_{k+2})`$,
2. $`1 - \frac{1}{C y_{k+2}} < R_{k+1} < 1`$,
3. $`y_{k+6} = \frac{R_{k+3} R_{k+4}}{R_k R_{k+1}} y_k < \min\!\left(\frac{y_k}{\lambda},\ \left(1 + \frac{C}{\lambda} y_{k+5}\right) y_k\right)`$,
4. **Key rational lower bound (`R_magic_lower`):**

   $$R_{k+2} > \frac{\lambda (y_k + C)}{y_k + C \lambda}.$$

### Step 2: Explicit Initial Data and Checkpoint Invariant

Set

$$u_* := \frac{\lambda^2}{40 C}, \qquad v_* := \frac{\lambda}{40 C}, \qquad y_0 = y_2 := \frac{\lambda^5}{10000 C}, \qquad y_1 := 2 y_0^2, \qquad \delta_0 := 2 y_1.$$

Then $`R_0 = \frac{y_2 y_0}{y_1} = \frac{1}{2} \in (\lambda, 1)`$, and the checkpoint predicate

$$\mathrm{Good}(n) :\iff y_n \le u_* \ \wedge \ y_{n+1} \le \delta_0 \ \wedge \ y_{n+2} \le v_*$$

holds at $`n = 0`$.

### Step 3: Stage 1 (Geometric Drift)

From $`\mathrm{Good}(n)`$ with $`\delta := y_{n+1} \le \delta_0`$, as long as $`y_{n+6j} \le u_*`$, each 6-step block (`drift_step`) satisfies $`y_{n+6(j+1)} > 2 y_{n+6j}`$, $`y_{n+6(j+1)+2} < y_{n+6j+2} \le v_*`$, and $`y_{n+6(j+1)+1} < (1 + \frac{C}{\lambda} y_{n+6(j+1)}) y_{n+6j+1}`$. By the Archimedean property, there is a least $`m \ge 1`$ with $`y_{n+6m} > u_*`$. Using the elementary rational product bound $`\prod_{j < m} (1 + a_j) \le \frac{1}{1 - \sum_{j < m} a_j}`$ (`prod_le_div_sub_sum`) and the geometric sum bound (`geom_sum_bound`), at $`n_1 := n + 6m`$ we obtain (`stage1_drift`):

$$u_* < y_{n_1} < \frac{u_*}{\lambda}, \qquad y_{n_1+1} \le \frac{11}{10} \delta.$$

### Step 4: Stage 2 (4-Block Crossover and Phase Shift)

Applying `crossover_step` four times ($`j = 0, 1, 2, 3`$) from $`n_1`$ to $`n_2 := n_1 + 24`$:

- Each block satisfies $`y_{k+6} > \frac{9}{10 \lambda} y_k`$ and $`y_{k+8} < \frac{102}{100} \frac{y_k + C \lambda}{y_k + C} y_{k+2}`$.
- Using $`y_{k+6} < y_k / \lambda`$, the telescoping lemma (`telescope_step`) yields

  $$y_{n_2+2} < \left(\frac{102}{100}\right)^4 \frac{11}{10} \left(\frac{4}{C} + \frac{1}{y_{n_2}}\right) \delta < \frac{1}{2} \delta.$$

- Simultaneously, $`y_{n_2+1} \le u_*`$ and $`y_{n_2+3} < 1 / y_{n_2} \le v_*`$, so shifting by $`+1`$ to $`n' := n_2 + 1 = n_1 + 25`$ restores $`\mathrm{Good}(n')`$ with $`y_{n'+1} < \frac{1}{2} y_{n+1}`$ (`stage2_crossover`, `cycle_step`).

### Step 5: Unboundedness

Iterating `cycle_step` $`t`$ times (`cycle_iter`) produces $`n`$ with $`y_{n+1} \le y_1 / 2^t`$, whence

$$C z_{n+4} = y_{n+4} = \frac{R_{n+1} R_{n+2}}{y_{n+1}} > \frac{\lambda}{y_{n+1}} \ge \frac{2^t \lambda}{y_1}.$$

By the Archimedean property of $`K`$, for every $`M \in K`$ there exists $`t \in \mathbb{N}`$ giving $`z_{n+4} > M`$.

## 3. Formalization & Verification Summary

- **File:** `Conjecture7Unbounded.lean` (2,466 lines)
- **Toolchain:** `leanprover/lean4:v4.36.0` (`Init`-only, zero external imports)
- **Main Theorems:**
  - `Conjecture7.conjecture7_resolved`: proves existence of strictly positive unbounded solutions (with strictly positive denominators) for all $`C \ge 12`$, $`0 < \alpha C^4 \le 1/10000`$ in any Archimedean linearly ordered field $`K`$.
  - `Conjecture7.conjecture7_exists_params`: explicit non-emptiness witness $`C = 12`$, $`\alpha = 1/300000000`$.
- **Axioms (`#print axioms`):** `[propext, Quot.sound]` only (does not even use `Classical.choice`).
- **Compile Time:** ~5 seconds.
- **Independent Verification:** `python verify_all.py` passes static audit, Lean compilation/axiom check, and 120-digit `Decimal` verification (`ALL CHECKS PASSED`).

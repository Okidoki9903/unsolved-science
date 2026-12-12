# Resolution of Cvetković–Rowlinson–Simić Conjecture 26 (2007)

## Status
**SOLVED_COMPLETE** — Unconditional proof of both the inequality and the complete equality characterization, formally verified in standalone `Init`-only Lean 4 (`v4.36.0`) and independently validated in Python.

## Problem Statement (Verbatim)
From **Dragoš Cvetković, Peter Rowlinson, and Slobodan K. Simić**, *"Eigenvalue bounds for the signless Laplacian"*, Publications de l'Institut Mathématique (Beograd), Nouvelle Série, tome 81(95) (2007), pp. 11–27 (and tracked as open/unresolved in subsequent surveys on the spectral theory of the signless Laplacian by Cvetković and Simić):

> **Conjecture 26.** For any connected graph $G$ of order $n \ge 4$ with independence number $\alpha$,
>
> $$
> q_1(G) + q_n(G) + 2\alpha \le 3n - 2
> $$
>
> with equality if and only if $G$ is a complete split graph $\mathrm{CS}(n, n - \alpha)$.

Here $Q(G) = D(G) + A(G)$ is the signless Laplacian matrix of $G$, with eigenvalues $`q_1(G) \ge q_2(G) \ge \dots \ge q_n(G) \ge 0`$, and $`\mathrm{CS}(n, n - \alpha) = K_{n-\alpha} \vee \overline{K_\alpha}`$ is the complete split graph formed by a clique of size $n - \alpha$ and an independent set of size $\alpha$ with all edges between them.

## Literature Audit
A comprehensive web literature audit through December 2026 confirmed that Conjecture 26 of Cvetković, Rowlinson, and Simić (2007) remained open and unresolved in the spectral graph theory literature. (Notably, while other conjectures from the 2007 list such as Conjectures 8, 9, 11, 16, 21, and 27–30 have been resolved in various works through late 2026, no prior proof or disproof of Conjecture 26 exists.)

## Proof Summary
Let $G$ be a connected simple graph of order $n \ge 4$ with independence number $\alpha$. Since $G$ is connected and $n \ge 4$, we have $1 \le \alpha \le n - 1$, and $k := n - \alpha \ge 1$.

1. **Spanning Subgraph Embedding into $\mathrm{CS}(n, n - \alpha)$.**
   Let $I \subseteq V(G)$ be a maximum independent set of size $|I| = \alpha$, and let $H = \mathrm{CS}(n, n - \alpha)$ be the complete split graph on the same vertex set $V(G)$ with independent set $I$ and clique $C = V(G) \setminus I$ of size $k = n - \alpha$. Because $I$ is independent in $G$, $G$ is a spanning subgraph of $H$ ($E(G) \subseteq E(H)$).

2. **Quadratic Form Monotonicity.**
   For any vector $x \in \mathbb{R}^n$,

$$
2\, x^T Q(G) x = \sum_{i \in V} \sum_{j \in V} \mathbf{1}_{G.\mathrm{adj}(i,j)} (x_i + x_j)^2.
$$

   Hence $E(G) \subseteq E(H)$ implies $x^T Q(G) x \le x^T Q(H) x$ for all $x \in \mathbb{R}^n$.

3. **Exact Extremal Spectrum of $H = \mathrm{CS}(n, n - \alpha)$.**
   Let $T = 3n - 2\alpha - 2$, $\Delta = (n - 2)^2 + 4 k \alpha > 0$, $s = \sqrt{\Delta} > 0$, and

$$
\lambda_+ = \frac{T + s}{2}, \qquad \lambda_- = \frac{T - s}{2}.
$$

   Then $`\lambda_+ + \lambda_- = T = 3n - 2\alpha - 2`$, and both $`\lambda_+, \lambda_-`$ satisfy the characteristic equation $(\lambda - (n + k - 2))(\lambda - k) = k \alpha$.
   Writing $`S_C = \sum_{i \in C} x_i`$, $`N_C = \sum_{i \in C} x_i^2`$, $`S_I = \sum_{i \in I} x_i`$, $`N_I = \sum_{i \in I} x_i^2`$, $`V_C = k N_C - S_C^2 \ge 0`$, and $`V_I = \alpha N_I - S_I^2 \ge 0`$, we establish the exact sum-of-squares identities

$$
k \alpha (\lambda_+ - k)(\lambda_+ \|x\|^2 - x^T Q(H) x) = \alpha(\lambda_+ - k)(\lambda_+ - (n-2)) V_C + k(\lambda_+ - k)^2 V_I + k\big(\alpha S_C - (\lambda_+ - k) S_I\big)^2 \ge 0,
$$

$$
k \alpha (k - \lambda_-)(x^T Q(H) x - \lambda_- \|x\|^2) = \alpha(k - \lambda_-)((n-2) - \lambda_-) V_C + k(k - \lambda_-)^2 V_I + k\big(\alpha S_C + (k - \lambda_-) S_I\big)^2 \ge 0,
$$

   which hold uniformly for all $1 \le \alpha \le n - 1$ (including $\alpha = 1$). Since $`k\alpha(\lambda_+ - k) > 0`$ and $`k\alpha(k - \lambda_-) > 0`$, this yields $`\lambda_- \|x\|^2 \le x^T Q(H) x \le \lambda_+ \|x\|^2`$ for all $x \in \mathbb{R}^n$. Both bounds are attained by explicit nonzero eigenvectors $`w_\pm(i) = k`$ for $i \in I$ and $`w_\pm(i) = \lambda_\pm - k`$ for $i \in C$, proving $`q_1(H) = \lambda_+`$ and $`q_n(H) = \lambda_-`$.

4. **Inequality.**
   Applying monotonicity to a $`q_1(G)`$-eigenvector $`v_1`$ of $G$ gives $`q_1(G) \le \lambda_+`$; applying monotonicity to the $`\lambda_-`$-eigenvector $`w_-`$ of $H$ gives $`q_n(G) \le \lambda_-`$. Summing yields

$$
q_1(G) + q_n(G) + 2\alpha \le \lambda_+ + \lambda_- + 2\alpha = 3n - 2.
$$


5. **Equality Characterization.**
   - ($\Leftarrow$) If $G = \mathrm{CS}(n, n - \alpha)$, then $`q_1(G) = \lambda_+`$ and $`q_n(G) = \lambda_-`$, so $`q_1(G) + q_n(G) + 2\alpha = 3n - 2`$.
   - ($\Rightarrow$) If $`q_1(G) + q_n(G) + 2\alpha = 3n - 2`$, then $`q_1(G) = \lambda_+`$ and $`q_n(G) = \lambda_-`$. Let $`v_1 \ne 0`$ be an eigenvector of $Q(G)$ for $`q_1(G)`$, and define $`u_i = |v_{1,i}| \ge 0`$. Then $`\|u\|^2 = \|v_1\|^2 > 0`$ and $`q_1(G)\|u\|^2 = v_1^T Q(G) v_1 \le u^T Q(G) u \le q_1(G)\|u\|^2`$, so $`u^T (q_1(G) I - Q(G)) u = 0`$. Since $`q_1(G) I - Q(G)`$ is positive semidefinite, $`Q(G) u = q_1(G) u`$. By connectivity of $G$ and nonnegativity of $u$, every coordinate satisfies $`u_i > 0`$. If any edge $\{a, b\} \in E(H) \setminus E(G)$ existed, then $`(u_a + u_b)^2 > 0`$ would force $`q_1(G)\|u\|^2 = u^T Q(G) u < u^T Q(H) u \le \lambda_+ \|u\|^2 = q_1(G)\|u\|^2`$, a contradiction. Therefore $E(G) = E(H)$ and $G = \mathrm{CS}(n, n - \alpha)$.

## Formal Verification Artifacts
- **Lean 4 Proof:** `SignlessLaplacianConjecture26.lean` (3,865 lines, standalone `Init`-only, zero external imports, zero custom axioms, zero warnings).
  - Constructs exact rational numbers (`RatQ`), concrete Cauchy real numbers (`Real`), and concrete square roots (`Real.exists_sqrt`) via bisection from first principles.
  - Main verified theorems:
    - `Conjecture26.conjecture26_ineq`
    - `Conjecture26.conjecture26_equality_iff`
    - `Conjecture26.completeSplit_has_extreme_eigenvalues`
  - Axioms checked via `#print axioms`: exclusively `[propext, Classical.choice, Quot.sound]`.
- **Independent Python Verification:** `verify_all.py` (stdlib-only).
  - Exhaustively verified all 38 connected labeled graphs of order $n = 4$, all 728 of order $n = 5$, and all 26,704 of order $n = 6$ (total 27,470 connected graphs).
  - Verified 832 random connected graphs across orders $n = 7, 8, 9, 10$, plus exact spectra of all complete split graphs $\mathrm{CS}(n, n-\alpha)$ for $4 \le n \le 14$, $1 \le \alpha \le n-1$.
  - Every graph satisfied $`q_1(G) \le \lambda_+`$, $`q_n(G) \le \lambda_-`$, and $`q_1(G) + q_n(G) + 2\alpha \le 3n - 2`$, with equality if and only if $G \cong \mathrm{CS}(n, n - \alpha)$.

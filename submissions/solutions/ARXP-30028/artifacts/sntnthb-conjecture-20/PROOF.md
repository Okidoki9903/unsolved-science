# Resolution of Boege–Petrović–Sturmfels Conjecture 20 and Progress on Gesmundo Part 2, Problem 13 (`ARXP-30028`)

## Status

- **Status:** `SOLVED_PART` (Complete resolution of the named conjecture **Boege–Petrović–Sturmfels Conjecture 20** cited in Gesmundo `arXiv:2304.10570v1`, Part 2, Section 2.4, together with exact determination of the real critical point counts for $2 \times 2$ probability matrices in both $\Delta_3$ and the signed hyperplane $H$, and an explicit infinite family for all orders $d \geq 3$).
- **Source:** Fulvio Gesmundo, *Geometry of Tensors: Open problems and research directions*, `arXiv:2304.10570v1` (2023), Part 2, Section 2.4 (*Best low rank approximations*), **Problem 13** and the immediately preceding **Conjecture 20** of Tobias Boege, Sonja Petrović, and Bernd Sturmfels (*Marginal Independence Models*, ISSAC 2022, `arXiv:2112.10287`).
- **Scope Non-Overlap:** Disjoint from all excluded items (Part 2 Problem 14 / PR #2628, Gesmundo Problem 19 / PR #3614, Problem 5 / PR #4134, and spec audit PR #1798).
- **Literature Audit (through December 2026):** Conjecture 20 of Boege–Petrović–Sturmfels (2022) and Problem 13 of Gesmundo (2023) remained open in the published and arXiv literature; no proof or counterexample for Conjecture 20 had appeared.

---

## Problem Statement

Let $\mathcal{S}(n_1,\dots,n_d) \subseteq \mathbb{R}^{n_1 \times \cdots \times n_d}$ denote the affine cone over the Segre variety of rank-one tensors, and let $H = \{ P \in \mathbb{R}^{n_1 \times \cdots \times n_d} : \sum_{i_1,\dots,i_d} P_{i_1,\dots,i_d} = 1 \}$ be the probability hyperplane. The **affine Euclidean distance (aED) problem** for a data tensor $U \in H$ asks for the critical points of the squared Frobenius distance

$$
f_U(P) = \sum_{i_1,\dots,i_d} (P_{i_1,\dots,i_d} - U_{i_1,\dots,i_d})^2 \quad \text{subject to } P \in \mathcal{S}(n_1,\dots,n_d) \cap H.
$$

1. **Conjecture 20 (Boege–Petrović–Sturmfels 2022, cited verbatim in Gesmundo 2023 before Problem 13):**
   If $U$ is a probability tensor with nonnegative coordinates ($U \in \Delta_{D-1}$, i.e., $u_\bullet \geq 0$ and $\sum u_\bullet = 1$), then among the $\mathrm{aEDdeg}(\mathcal{S}(n_1,\dots,n_d))$ complex critical points of the aED problem, there is **precisely one** with real entries.
2. **Problem 13 (Gesmundo 2023, Part 2):**
   Determine the possible numbers of real elements among the $\mathrm{aEDdeg}(\mathcal{S}(n_1,\dots,n_d))$ critical points of a probability tensor.

---

## Summary of Main Results

### Global Algebraic Isomorphism of the Affine Segre Slice
For binary formats $2 \times \cdots \times 2$ ($d$ factors), any rank-one tensor $P = v^{(1)} \otimes \cdots \otimes v^{(d)}$ with $\sum P = 1$ satisfies $\prod_{k=1}^d (v_0^{(k)} + v_1^{(k)}) = 1$, hence possesses a unique normalization $v^{(k)} = (q_k, 1 - q_k)$. The parametrization

$$
\Phi_d : \mathbb{A}^d \xrightarrow{\;\sim\;} \mathcal{S}(2,\dots,2) \cap H, \qquad \Phi_d(q)_{i_1,\dots,i_d} = \prod_{k=1}^d q_k^{1-i_k}(1-q_k)^{i_k},
$$

is a global algebraic isomorphism whose inverse is given by the $1$-dimensional marginals $q_k = \sum_{i_k = 0} P_i$. Consequently, $\mathcal{S}(2,\dots,2) \cap H$ is smooth everywhere and the critical points of $f_U$ on $\mathcal{S}(2,\dots,2) \cap H$ are in exact bijection with the solutions of $\nabla_q f_U(\Phi_d(q)) = 0$ (preserving reality).

### Theorem 1 — Conjecture 20 Holds for All $2 \times 2$ Nonnegative Probability Matrices ($\mathcal{S}(2,2)$, $\mathrm{aEDdeg} = 5$)
For every nonnegative $2 \times 2$ probability matrix $U \in \Delta_3$, the aED problem has **at most one** real critical point (and hence **exactly one** over $\mathbb{R}$, by the Intermediate Value Theorem on the monic degree-5 eliminant).

**Proof outline:** Setting $X = 2q_1 - 1$, $Y = 2q_2 - 1$, and Walsh–Hadamard coordinates $a = u_{00}+u_{01}-u_{10}-u_{11}$, $b = u_{00}-u_{01}+u_{10}-u_{11}$, $c = u_{00}-u_{01}-u_{10}+u_{11}$, the critical equations are

$$
X(1 + Y^2) = a + cY, \qquad Y(1 + X^2) = b + cX.
$$

Eliminating $X$ gives the monic degree-5 polynomial

$$
P_U(Y) = Y^5 - bY^4 + 2Y^3 + (ac - 2b)Y^2 + (1 + a^2 - c^2)Y - (b + ac).
$$

For any $Y_1 < Y_2$ with $m = (Y_1 + Y_2)/2$ and $d = (Y_2 - Y_1)/2 > 0$, we have the exact algebraic Taylor identity

$$
P_U(m + d) - P_U(m - d) = 2d\Big(P_U'(m) + 2(5m^2 - 2bm + 1)d^2 + d^4\Big).
$$

Using explicit sum-of-squares decompositions over the tetrahedron $\Delta_3$ (reducing via symmetries $(Y,b,c)\mapsto(-Y,-b,-c)$ and $(a,c)\mapsto(-a,-c)$ to $Y \geq 0, a \geq c$, and splitting at $Y \geq 1$, $0 \leq Y < 1$ with $s = a-c \in [0,1]$ vs $s \in (1,2]$), we prove $P_U'(m) \geq 0$ for all $m \in \mathbb{R}$. Since $\lvert b \rvert \leq 1$, $4(5m^2 - 2bm + 1) = (4m - b)^2 + 4m^2 + (1 - b^2) + 3 > 0$. Thus $P_U$ is strictly increasing on all of $\mathbb{R}$, yielding uniqueness over every ordered field $F$.

### Theorem 2 — Complete Generic Real Count Spectrum $\{1, 3, 5\}$ for Signed $2 \times 2$ Matrices in $H$
When $U \in H = \{\sum u_{ij} = 1\}$ is allowed to have arbitrary real entries summing to $1$, all odd counts $\{1, 3, 5\}$ up to $\mathrm{aEDdeg}(\mathcal{S}(2,2)) = 5$ occur for generic $U \in H$:
- **1 real critical point:** $U_1 = \tfrac{1}{4}((1, 1), (1, 1))$, unique critical point $(q_1, q_2) = (1/2, 1/2)$.
- **3 real critical points:** $U_3 = ((3/4, -1/4), (-1/4, 3/4))$, exact real critical points $\{(0,0), (1/2,1/2), (1,1)\}$.
- **5 real critical points:** $U_5 = ((-5/4, -7/4), (-7/4, 23/4))$ ($a = b = -7, c = 8$), whose eliminant $P_{U_5}(Y) = Y^5 + 7Y^4 + 2Y^3 - 42Y^2 - 14Y + 63$ strictly alternates signs across the six rational points $-6 < -5 < -3 < -3/2 < 3/2 < 2$ (with values $-501, 83, -3, 339/32, -87/32, 27$), yielding $5$ distinct simple real roots over $\mathbb{R}$.

### Theorem 3 — Disproof of Conjecture 20 for $2 \times 2 \times 2$ Strictly Positive Probability Tensors ($\mathcal{S}(2,2,2)$, $\mathrm{aEDdeg} = 17$)
**Conjecture 20 is FALSE** already in the smallest 3-way tensor format $2 \times 2 \times 2$, even for **strictly positive** probability tensors in the interior $\Delta_7^\circ$.

Consider the strictly positive rational probability tensor

$$
U^{\ast} = \frac{107}{256}(e_{000} + e_{111}) + \frac{7}{256}\sum_{(i,j,k) \notin \{(0,0,0),(1,1,1)\}} e_{ijk} \in \Delta_7^\circ
$$

corresponding to Walsh–Hadamard parameter $c = 25/32 \in (1/2, 1)$.
1. **Exact complete classification:** Over every ordered field $F$ (in particular $\mathbb{R}$), the aED critical equations for $U^{\ast}$ have **exact solution set of cardinality 3**, all exact rational points strictly inside $(0,1)^3$:

$$
q^{(0)} = \left(\frac{1}{2}, \frac{1}{2}, \frac{1}{2}\right), \qquad q^{(+)} = \left(\frac{3}{4}, \frac{3}{4}, \frac{3}{4}\right), \qquad q^{(-)} = \left(\frac{1}{4}, \frac{1}{4}, \frac{1}{4}\right).
$$

   The completeness proof shows algebraically that for any $c \in (0, 1]$, every real solution $(X, Y, Z)$ of the Walsh–Hadamard critical system $X(1+Y^2)(1+Z^2) = c(Y+Z)$ (and cyclic permutations) must satisfy $X = Y = Z$, where the equation factors for $c = 25/32$ as $X(2X-1)(2X+1)(4X^2+9) = 0$.
2. **Non-degeneracy and open-set stability:** In Walsh–Hadamard coordinates, the Hessian $\frac{1}{2}H_X(t,t,t)$ has eigenvalues $(a + 2b)$ (multiplicity 1) and $(a - b)$ (multiplicity 2), where $a = (1+t^2)^2$ and $b = 2t^2(1+t^2) - 25/32$:
   - At $q^{(0)}$ ($t = 0$): eigenvalues $-9/16 < 0$ and $57/32 > 0$, $\det = -29241/16384 < 0$ (non-degenerate saddle point).
   - At $q^{(\pm)}$ ($t = \pm 1/2$): eigenvalues $5/4 > 0$ and $55/32 > 0$, $\det = 15125/4096 > 0$ (two strict local/global minima).
   - Objective values: $f_{U^{\ast}}(q^{(+)}) = f_{U^{\ast}}(q^{(-)}) = 1651/8192 < 1875/8192 = f_{U^{\ast}}(q^{(0)})$.
   - By the Implicit Function Theorem, an open Euclidean ball of generic strictly positive probability tensors in $\Delta_7^\circ$ around $U^{\ast}$ has at least $3$ (in fact $3$) real critical points.
3. **Companion uniqueness example:** For $U_{1/4} \in \Delta_7^\circ$ ($c = 1/4$, entries $7/32$ on the two corners and $3/32$ elsewhere), the unique real critical point is $(1/2, 1/2, 1/2)$, so both $1$ and $3$ real critical points occur in $\Delta_7^\circ$.

### Theorem 4 — Infinite Family Disproving Conjecture 20 for Every Order $d \geq 3$
For every integer $d \geq 3$, define

$$
c_d = \frac{5^{d-1}}{6^{d-1} - 2^{d-1}} \in (0, 1), \qquad U_d = \frac{1 - c_d}{2^d}\mathbf{1} + \frac{c_d}{2}\big(e_{0,\dots,0} + e_{1,\dots,1}\big) \in \Delta_{2^d - 1}^\circ.
$$

Then $U_d$ has strictly positive rational entries summing to $1$, and the exact $k$-th partial derivative of $f_{U_d}(\Phi_d(q))$ at any diagonal point $q = (q_0, \dots, q_0)$ equals

$$
\frac{\partial f_{U_d}}{\partial q_k}(q_0,\dots,q_0) = 2\left[(2q_0 - 1)\big(q_0^2 + (1-q_0)^2\big)^{d-1} - \frac{c_d}{2}\big(q_0^{d-1} - (1-q_0)^{d-1}\big)\right],
$$

which vanishes at all three distinct rational points $q_0 \in \{1/4, 1/2, 3/4\} \subset (0, 1)$ for every $d \geq 3$.

---

## Lean 4 Formalization and Verification

- **Lean file:** [`AffineEDProbabilityTensors.lean`](AffineEDProbabilityTensors.lean) (2,858 lines, 100% standalone `Init`-only Lean 4 `v4.36.0`, zero external imports, zero custom axioms, includes a first-principles construction of the concrete rational field `Rat0` satisfying `OrderedField`).
- **Verification script:** [`verify_all.py`](verify_all.py) (portable Python 3 stdlib-only).

### Main Formalized Theorems and Axiom Footprints

| Theorem | Mathematical Statement | Axiom Footprint |
|---|---|---|
| `AffineEDProbabilityTensors.segreParamD_sum_one` | Global Segre slice sums to $1$ for all $d$ | `[propext, Classical.choice, Quot.sound]` |
| `AffineEDProbabilityTensors.conjecture20_true_2x2` | Theorem 1: Uniqueness on $\Delta_3$ for all $2 \times 2$ probability matrices | `[propext, Classical.choice, Quot.sound]` |
| `AffineEDProbabilityTensors.signed2x2_one_real_crit` | Theorem 2 ($k=1$): Unique critical point for $U_1 \in H$ | `[propext, Classical.choice, Quot.sound]` |
| `AffineEDProbabilityTensors.signed2x2_three_real_crits` | Theorem 2 ($k=3$): Exact 3 critical points for $U_3 \in H$ | `[propext, Classical.choice, Quot.sound]` |
| `AffineEDProbabilityTensors.signed2x2_five_sign_changes` | Theorem 2 ($k=5$): 5 strict sign changes of $P_{U_5}$ for $U_5 \in H$ | `[propext, Classical.choice, Quot.sound]` |
| `AffineEDProbabilityTensors.U_star_crits_complete` | Theorem 3a: Complete classification of all real critical points of $U^{\ast} \in \Delta_7^\circ$ (exact count $3$) | `[propext, Classical.choice, Quot.sound]` |
| `AffineEDProbabilityTensors.conjecture20_false_2x2x2` | Theorem 3b: Disproof of Conjecture 20 for $2 \times 2 \times 2$ strictly positive tensors | `[propext, Classical.choice, Quot.sound]` |
| `AffineEDProbabilityTensors.U_star_crits_nondegenerate` | Theorem 3c: Exact non-degenerate Hessians & eigenvalues at all 3 critical points of $U^{\ast}$ | `[propext, Classical.choice, Quot.sound]` |
| `AffineEDProbabilityTensors.U_star_strictly_better_minima` | Exact objective values $1651/8192 < 1875/8192$ separating global minima from saddle | `[propext, Classical.choice, Quot.sound]` |
| `AffineEDProbabilityTensors.U_quarter_unique_crit` | Companion uniqueness ($1$ real critical point) for $U_{1/4} \in \Delta_7^\circ$ | `[propext, Classical.choice, Quot.sound]` |
| `AffineEDProbabilityTensors.conjecture20_false_all_d_ge_3` | Theorem 4: Infinite family $U_d \in \Delta_{2^d - 1}^\circ$ disproving Conjecture 20 for all $d \geq 3$ | `[propext, Classical.choice, Quot.sound]` |

### Verification Commands

```bash
lean AffineEDProbabilityTensors.lean
python verify_all.py
```

Both commands exit with code `0` and zero warnings.

### Remaining Open Aspect of Problem 13
While **Conjecture 20 of Boege–Petrović–Sturmfels** is completely resolved (proved TRUE for $2 \times 2$ probability matrices and DISPROVED for all orders $d \geq 3$ via explicit strictly positive counterexamples), the full classification of all possible real critical point counts in Problem 13 for arbitrary higher formats $n_1 \times \cdots \times n_d$ (such as whether $3 \times 3$ nonnegative matrices always have a unique real critical point, or whether counts $> 3$ occur in $\Delta_7$ for $2 \times 2 \times 2$) remains an interesting direction for further work.

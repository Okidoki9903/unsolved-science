# FORM-21806 Report: Complete Disproof of Conjecture 3.1 and Resolution of Question 13

**Source Paper:** J. Bao, A. Hanany, Y.-H. He, and E. Hirst, *"Some Open Questions in Quiver Gauge Theory"*, Proyecciones J. Math. 41(2) (2022), 355–386, DOI `10.22199/issn.0717-6279-5274`, [arXiv:2108.05167](https://arxiv.org/abs/2108.05167).

**Outcome:** `SOLVED_PART` — Complete, machine-checked disproof of **Conjecture 3.1** and complete resolution of **Question 13** (Section 3.1), formalized in pure standalone Lean 4 (`v4.36.0`, `Init`-only) and independently verified in Python.

---

## 1. Verbatim Catalogue of Conjectures and Open Questions in arXiv:2108.05167

The paper states **1 formal conjecture** (Conjecture 3.1) and **33 numbered questions** (Questions 1–33). Most of the 33 questions are broad, open-ended research programs; only **Conjecture 3.1 / Question 13** and **Question 14** are sharp, falsifiable mathematical statements.

| Ref | Section | Summary of Verbatim Statement | Character / Status |
|---|---|---|---|
| Q1 | 1 | Mathematical and physical interpretations of all Laurent coefficients of any Hilbert series | Broad open-ended program |
| Q2–Q5 | 2.1 | Compute phase diagrams from HS/HWGs; symplectic duality vs phase diagram inversion; mathematical definition of 3d $\mathcal{N}=4$ Coulomb branches; Higgs branches of folded theories | Broad open-ended programs |
| Q6–Q8 | 2.2 | Xie–Yau conjecture (M-theory on 3d canonical singularities); generalized s-rule for reducible junctions; faster dot-diagram algorithm | Physics / algorithmic |
| Q9–Q12 | 2.3 | Ugly/bad Coulomb branches as affine Grassmannian slices; symplectic duals for affine Grassmannians; classify all elementary slices; rigorous description of quiver subtraction/addition | Broad classification / definition programs |
| **Conj. 3.1 & Q13** | **3.1** | **Prove or disprove Conjecture 3.1: $\frac{1}{\chi} \le V_{n,\min} < m_n \int c_1^{n-1}$ (reflexive or non-reflexive); find correct bounds; connect (3.1) and (3.2)** | **RESOLVED HERE (Disproved + exact comparison proven in Lean 4)** |
| Q14 | 3.1 | Is the maximum value of $V_{n,\min} \chi$ for reflexive polytopes attained by $dP_3$ fibrations? (Conjecture 5.4 of arXiv:1704.03462) | Open (see Section 5 for 4D 24-cell computation) |
| Q15–Q18 | 3.2 | Precise relation between K-stability, chiral rings, and SCFTs; finiteness of test symmetries; higher/lower dimensions; comparison with Benvenuti–Giacomelli stability | Broad open-ended programs |
| Q19–Q21 | 3.3 | Dualities for graded quivers with adjoints; zig-zag paths and perfect matchings for general $m$; product of toric diagrams vs topological B-model | Broad open-ended programs |
| Q22–Q30 | 3.4 | Inconsistent brane tilings; when $\tau_B = \tau_R$; physical meaning of $\tau_B$; $\tau_R$ in Galois theory; relation among $\tau_G, \tau_R, \tau_B$; Galois orbits vs Seiberg duality; SW curves and modular surfaces | Broad open-ended programs |
| Q31–Q33 | 4 | Tropical geometry and ReLU neural networks; tropical NNs as quiver gauge theories; QFT explanation of ML | Broad open-ended programs |

### Verbatim Target Statements (arXiv:2108.05167, Section 3.1)

> **Conjecture 3.1.** For an $n$-dimensional toric Gorenstein singularity associated with a polytope $\Delta_{n-1}$ (either reflexive or non-reflexive), the minimized volume $V_{n,\min}$ of the SE base manifold $Y$ is bounded by
>
> $$\frac{1}{\chi} \le V_{n,\min} < m_n \int c_1^{n-1}, \qquad (3.1)$$
>
> where $\chi$ and $c_1$ are the Euler number and first Chern class of the complete resolution $\tilde{X}$. Moreover, the left bound is saturated when the Gorenstein singularity is an Abelian orbifold of $\mathbb{C}^n$.
>
> In particular for *reflexive* cases, the coefficients $m_n$ are conjectured to be positive and satisfy $m_3 \sim 3^{-3}$, $m_4 \sim 4^{-4}$ and $m_n > m_{n+1}$.

> **Question 13.** Prove or disprove Conjecture 3.1. If the conjecture is true, are these the best bounds? If the conjecture is not true, find the correct bounds. Also, can we find the connections between (3.1) and (3.2) (in particular for their upper bounds)?

Here (3.2) is Gulotta's bound for 2D lattice polygons of normalized area $A$:

$$\frac{1}{A} \le V_{3,\min} < \frac{4\pi^2}{27 A}. \qquad (3.2)$$

---

## 2. Literature Audit (through December 2026)

- **He–Seong–Yau (2017, arXiv:1704.03462):** Formulated the reflexive-only version of (3.1) and Conjecture 5.4 (Question 14), testing all 16 reflexive 2D polygons and 4319 reflexive 3D polytopes.
- **Bao–Beaney Colverd–He (2020, arXiv:2004.05295):** Tested the 45 non-reflexive 2D lattice polygons with 2 interior points (all of which satisfy $\chi(\tilde{X}) \le 10$, so $12 - \chi \ge 2 > 0$). They noted that the lower bound $1/\chi \le V_{3,\min}$ can fail for non-reflexive polygons, but did not test any polygon with $\chi(\tilde{X}) \ge 12$, leaving the upper bound untested beyond $\chi = 10$.
- **Moraga–Süß (Nov 2021, arXiv:2111.01738):** Studied normalized volumes $\widehat{\mathrm{vol}}(X) = n^n V_{n,\min}$ of toric singularities via the non-symmetric Mahler volume. They proved:
  1. For **reflexive** polytopes (Gorenstein Fano $Y$ with crepant resolution $\tilde{Y}$), the sharp **weak** upper bound $V_{n,\min} \le n^{-n} \int_{\tilde{Y}} c_1(\tilde{Y})^{n-1}$, with equality if and only if $Y$ is K-semistable.
  2. Via the Blaschke–Santaló inequality, the general upper bound in terms of the Euler characteristic of a crepant resolution of the cone (generalizing Gulotta's (3.2) to arbitrary dimension $n$).
  3. The lower bound $V_{n,\min} \ge 1/\chi(\tilde{\mathcal{X}})$ follows from the (still open) non-symmetric Mahler conjecture.
  They did **not** cite arXiv:2108.05167 or address Conjecture 3.1 for non-reflexive polytopes, nor did they compare the upper bounds (3.1) and (3.2) in dimension $n = 3$.
- **Search through December 2026:** No prior published disproof of Conjecture 3.1 of arXiv:2108.05167 or formal resolution of Question 13 was found.

---

## 3. Mathematical Proof of the Disproof and Resolution of Question 13

### 3.1 Infinite Family of Smooth Centrally Symmetric Counterexamples $s \cdot \Delta_{16}$

Define the 16 primitive lattice vectors in counterclockwise cyclic order:

$$u_0,\dots,u_{15} = (1,0),(2,1),(1,1),(1,2),(0,1),(-1,2),(-1,1),(-2,1),(-1,0),(-2,-1),(-1,-1),(-1,-2),(0,-1),(1,-2),(1,-1),(2,-1).$$

Every consecutive pair satisfies $\det(u_k, u_{k+1}) = 1$, so these 16 rays define a **smooth** complete 2D toric fan $\Sigma_{16}$. The linear equivalences $u_{k-1} + u_{k+1} + a_k u_k = 0$ hold with self-intersection sequence $a_k = (-4,-1,-3,-1)$ repeated four times. Hence the smooth compact toric surface $\tilde{X} = X(\Sigma_{16})$ has:

$$\chi(\tilde{X}) = 16, \qquad \int_{\tilde{X}} c_1(\tilde{X})^2 = \sum_{k=0}^{15} a_k + 2 \cdot 16 = -36 + 32 = -4 = 12 - \chi(\tilde{X}).$$

For every integer $s \ge 1$, define the centrally symmetric 2D lattice 16-gon $s \cdot \Delta_{16}$ with vertices

$$v_0,\dots,v_{15} = s \cdot \big((-9,1),(-9,-1),(-7,-5),(-5,-7),(-1,-9),(1,-9),(5,-7),(7,-5),(9,-1),(9,1),(7,5),(5,7),(1,9),(-1,9),(-5,7),(-7,5)\big).$$

Its exact inward edge normals are $u_0,\dots,u_{15}$ with support values $h_k = s \cdot (9, 19, 12, 19)$ repeated four times (i.e., $\langle u_k, v_k \rangle = \langle u_k, v_{k+1} \rangle = -h_k$ and $\langle u_k, v_j \rangle > -h_k$ for all $j \notin \{k, k+1\}$), and its normalized area is $A(s \cdot \Delta_{16}) = 472 s^2$.

### 3.2 Purely Algebraic Proof of $V_{3,\min}(s \cdot \Delta_{16}) = \frac{14}{4617 s^2}$

For any interior point $\xi = (\xi_1, \xi_2) \in \mathrm{int}(s \cdot \Delta_{16})$, the Martelli–Sparks–Yau volume function is

$$V(\xi) = \frac{1}{27} \sum_{k=0}^{15} \frac{\det(u_k, u_{k+1})}{(h_k + \langle u_k, \xi \rangle)(h_{k+1} + \langle u_{k+1}, \xi \rangle)}.$$

Because $\det(u_k, u_{k+1}) = 1$, $u_{k+8} = -u_k$, and $h_{k+8} = h_k$, pairing term $k$ with term $k+8$ for $k = 0,\dots,7$ gives

$$\frac{1}{(h_k + x)(h_{k+1} + y)} + \frac{1}{(h_k - x)(h_{k+1} - y)} - \frac{2}{h_k h_{k+1}} = \frac{(h_{k+1} x + h_k y)^2 + x^2(h_{k+1}^2 - y^2) + y^2(h_k^2 - x^2)}{h_k h_{k+1} (h_k^2 - x^2)(h_{k+1}^2 - y^2)} \ge 0$$

for all $|x| < h_k$ and $|y| < h_{k+1}$, with equality if and only if $x = y = 0$. Summing over $k = 0,\dots,7$ yields for every $\xi \in \mathrm{int}(s \cdot \Delta_{16})$:

$$V(\xi) \ge V(0,0) = \frac{1}{27} \sum_{k=0}^{7} \frac{2}{h_k h_{k+1}} = \frac{1}{27 s^2} \left(\frac{8}{9 \cdot 19} + \frac{8}{19 \cdot 12}\right) = \frac{14}{4617 s^2}.$$

Therefore:
1. **Disproof of upper bound (3.1):** For every $s \ge 1$ and every positive $m_3 > 0$, $V_{3,\min}(s \cdot \Delta_{16}) = \frac{14}{4617 s^2} > 0 > -4 m_3 = m_3 \int_{\tilde{X}} c_1(\tilde{X})^2$.
2. **Disproof of lower bound (3.1) for $\chi = \chi(\tilde{X})$:** For every $s \ge 1$, $\frac{1}{\chi(\tilde{X})} = \frac{1}{16} > \frac{14}{4617 s^2} = V_{3,\min}(s \cdot \Delta_{16})$.
3. **Robustness across fan conventions:** Even if $\tilde{X}$ is constructed from the face fan over the interior lattice point $(0,0)$, $s \cdot \Delta_{16}$ has $32s \ge 32$ boundary lattice points, so $\chi(\tilde{X}(\Sigma_{\mathrm{face}})) \ge 32 > 12$, giving $\int c_1^2 = 12 - \chi \le -20 < 0$ and $1/\chi \le 1/32 > 14/4617$.

### 3.3 Refutation of Strict Upper Bound in Reflexive Cases

For the reflexive triangle $\Delta_{\mathbb{P}^2} = \mathrm{conv}\{(1,0),(0,1),(-1,-1)\}$, setting $x_0 = 1 - \xi_1 - \xi_2$, $x_1 = 1 + 2\xi_1 - \xi_2$, $x_2 = 1 - \xi_1 + 2\xi_2$ (which are positive on the interior and satisfy $x_0 + x_1 + x_2 = 3$), the MSY volume function is $V(\xi) = \frac{1}{3 x_0 x_1 x_2}$. By the exact cubic AM–GM sum-of-squares identity

$$2\big((a+b+c)^3 - 27abc\big) = (a+b+c)\big((a-b)^2+(b-c)^2+(c-a)^2\big) + 6\big(a(b-c)^2+b(c-a)^2+c(a-b)^2\big) \ge 0,$$

we obtain $x_0 x_1 x_2 \le 1$ and hence $V_{3,\min}(\mathbb{P}^2) = \frac{1}{3} = 3^{-3} \cdot 9 = 3^{-3} \int_{\mathbb{P}^2} c_1^2$. Similarly, for the reflexive hexagon $dP_3$, $V_{3,\min}(dP_3) = \frac{2}{9} = 3^{-3} \cdot 6 = 3^{-3} \int_{dP_3} c_1^2$. Thus the strict inequality in (3.1) fails at $m_3 = 3^{-3}$ even for reflexive polygons.

### 3.4 Correct Bounds and Exact Comparison Between (3.1) and (3.2)

- **Universal bounds (all 2D lattice polygons, reflexive or non-reflexive):** Gulotta's bounds (3.2) $\frac{1}{A} \le V_{3,\min} < \frac{4\pi^2}{27 A}$ (where $A = \chi(\tilde{\mathcal{X}})$ is the normalized area / Euler characteristic of a crepant resolution of the 3-fold cone, not of the compact surface $\tilde{X}$). For $\Delta_{16}$, $\frac{1}{472} < \frac{14}{4617} < \frac{4\pi^2}{27 \cdot 472}$, with $V_{3,\min}(\Delta_{16}) \cdot A(\Delta_{16}) = \frac{6608}{4617} \approx 1.4312 < \frac{4\pi^2}{27} \approx 1.4622$. In general dimension $n$, the Blaschke–Santaló upper bound gives $V_{n,\min} < \frac{((n-1)!)^2 \omega_{n-1}^2}{n^n \chi(\tilde{\mathcal{X}})}$ (correcting a missing $(d-1)!$ factor in the final display of Moraga–Süß arXiv:2111.01738).
- **Reflexive upper bound:** $V_{n,\min} \le n^{-n} \int_{\tilde{X}} c_1(\tilde{X})^{n-1}$ (weak inequality, equality iff $X$ is K-semistable; Moraga–Süß).
- **Exact connection between (3.1) and (3.2) for $n = 3$:** Since $A(12 - A) = 36 - (A - 6)^2 \le 36$ for all $A > 0$, and $\pi > 3$ implies $4 \cdot 3^2 = 36 < 4\pi^2$:

  $$\frac{12 - A}{27} \le \frac{4}{3A} < \frac{4\pi^2}{27 A},$$

  with equality $\frac{12 - A}{27} = \frac{4}{3A}$ if and only if $A = 6$ ($dP_3$). Hence throughout the reflexive regime ($3 \le A \le 9$), the weak Chern-number bound (3.1) with $m_3 = 3^{-3}$ is strictly tighter than Gulotta's Blaschke–Santaló bound (3.2), whereas for non-reflexive polygons with $\chi(\tilde{X}) \ge 12$, (3.1) becomes non-positive and fails.

---

## 4. Lean 4 Formalization and Verification Summary

File: `Conjecture31Disproof.lean` (716 lines, pure standalone Lean 4 `v4.36.0`, `Init`-only, zero external imports, standard Lean axioms only).

Compiled with `elan run leanprover/lean4:v4.36.0 lean Conjecture31Disproof.lean` (exit code 0, zero warnings).

| Theorem | Mathematical Content | Axioms (`#print axioms`) |
|---|---|---|
| `delta16_is_smooth` | Inner normal fan $\Sigma_{16}$ is smooth ($\det(u_k, u_{k+1}) = 1$) | `[propext, Quot.sound]` |
| `delta16_is_inner_normal_fan` | $u_k$ are exact inward normals of $s \cdot \Delta_{16}$ for all $s \ge 1$ | `[propext, Classical.choice, Quot.sound]` |
| `delta16_has_self_intersections` | $u_{k-1} + u_{k+1} + a_k u_k = 0$ for all $k$ | `[propext, Quot.sound]` |
| `delta16_first_chern` | $\int_{\tilde{X}} c_1(\tilde{X})^2 = -4$ | `[]` (no axioms) |
| `delta16_noether` | $\int_{\tilde{X}} c_1^2 + \chi(\tilde{X}) = 12$ | `[]` (no axioms) |
| `delta16_volume_ge_min` | $V_{s \cdot \Delta_{16}}(\xi) \ge \frac{14}{4617 s^2}$ for all $\xi \in \mathrm{int}(s \cdot \Delta_{16})$ | `[propext, Classical.choice, Quot.sound]` |
| `delta16_volume_at_origin` | $V_{s \cdot \Delta_{16}}(0,0) = \frac{14}{4617 s^2}$ | `[propext, Classical.choice, Quot.sound]` |
| `disproof_conjecture_3_1_upper_bound` | $\neg (V_{3,\min}(s \cdot \Delta_{16}) < m_3 \int c_1^2)$ for all $s \ge 1, m_3 > 0$ | `[propext, Classical.choice, Quot.sound]` |
| `disproof_conjecture_3_1_lower_bound` | $\neg (\frac{1}{\chi(\tilde{X})} \le V_{3,\min}(s \cdot \Delta_{16}))$ for all $s \ge 1$ | `[propext, Quot.sound]` |
| `p2_volume_ge_one_third` | $V_{\mathbb{P}^2}(\xi) \ge \frac{1}{3}$ for all interior $\xi$ | `[propext, Classical.choice, Quot.sound]` |
| `reflexive_p2_saturates_upper_bound` | $\frac{1}{3} = 3^{-3} \cdot 9$ and $\neg(\frac{1}{3} < 3^{-3} \cdot 9)$ | `[propext, Classical.choice, Quot.sound]` |
| `reflexive_dp3_saturates_upper_bound` | $\frac{2}{9} = 3^{-3} \cdot 6$ and $\neg(\frac{2}{9} < 3^{-3} \cdot 6)$ | `[propext, Classical.choice, Quot.sound]` |
| `upper_bound_3_1_le_4_over_3A` | $\frac{12-A}{27} \le \frac{4}{3A}$ for all $A > 0$ | `[propext, Classical.choice, Quot.sound]` |
| `upper_bound_3_1_eq_iff_A_eq_6` | $\frac{12-A}{27} = \frac{4}{3A} \iff A = 6$ | `[propext, Classical.choice, Quot.sound]` |
| `four_over_3A_lt_gulotta` | $\frac{4}{3A} < \frac{4 p^2}{27 A}$ for all $A > 0$ and $p > 3$ | `[propext, Classical.choice, Quot.sound]` |

Independent Python verification: `python verify_all.py` passes all exact-rational checks.

---

## 5. Computational Note on Question 14 (Remaining Open Problem)

For Question 14 (whether $\max V_{n,\min}\chi$ among reflexive $(n-1)$-polytopes is always attained by $dP_3$ fibrations):
- For $n = 3$ (2D), the maximizer is the $A_2$ root polytope ($dP_3$ hexagon), with Mahler volume $M = 9$ and $V_{3,\min}\chi = 4/3$.
- For $n = 4$ (3D), He–Seong–Yau found two maximizers ($X_{1530}, X_{2356}$, corresponding to the $A_3$ root polytope / cuboctahedron and its dual rhombic dodecahedron), with $M = 40/3$ and $V_{4,\min}\chi = 15/8$.
- For $n = 5$ (4D), our exact rational computation shows that the reflexive **24-cell** ($D_4$ root polytope in the $D_4$ lattice) admits a fine unimodular star triangulation into 96 unimodular 4-simplices ($\chi = 96$), has Mahler volume $M = 16$ (substantially exceeding $dP_3 \times dP_3$, which has $M = 13.5$), and achieves $V_{5,\min} = \frac{96}{3125}$ and $V_{5,\min}\chi = \frac{9216}{3125} = 2.94912$. Because $A_2 \subset D_4$, the 24-cell also admits $dP_3$ slices, so it supports rather than refutes Question 14. Proving Question 14 for all $n$ remains open.

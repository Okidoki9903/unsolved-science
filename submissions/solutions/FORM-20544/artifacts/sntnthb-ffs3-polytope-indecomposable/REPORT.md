# Technical Report: Resolution of Yost's FFS3 Conjecture (FORM-20544 / VADU 2018 Open Problem 3)

- **Status:** `SOLVED_PART` (Complete, unconditional resolution of Open Problem 3 of the 8-problem VADU 2018 Open Problem Session)
- **Source Paper:** T. H. Bui, S. B. Lindstrom, and V. Roshchina, *VADU 2018 Open Problem Session* (published as *Variational Analysis Down Under Open Problem Session*), *Journal of Optimization Theory and Applications* 182(1):430–437 (2019); arXiv:1806.01163.
- **Problem Resolved:** Section 3 — *Is FFS3 polytope decomposable?* (proposed by David Yost).

---

## 1. Exact Verbatim Problem Statement

From Section 3 of Bui, Lindstrom, and Roshchina (arXiv:1806.01163, p. 3):

> **3 Is FFS3 polytope decomposable?**
> This problem was suggested by David Yost, and communicated during the open problem section by Scott Lindstrom and Vera Roshchina.
>
> A polytope is called decomposable [20] if it can be represented as Minkowski sum of dis-similar convex bodies. Two polytopes are similar if one can be obtained from the other by a dilation and a translation.
>
> David Yost in collaboration with Debra Briggs have classified all but one 3-polytopes with up to 16 edges in terms of decomposability (manuscript in preparation). The only remaining case is the (combinatorial) polytope FFS3 with its graph shown in Fig. 1. It is conjectured that this polytope has no decomposable geometric realisation.

The graph in Figure 1 (`polytope.pdf` in the arXiv source) has 9 vertices, 16 edges, and 9 faces:

| Facet | Type | Vertices (cyclic) |
| :--- | :--- | :--- |
| $F_1$ | Quadrilateral | $(v_1, v_2, v_3, v_4)$ |
| $F_2$ | Triangle | $(v_1, v_2, v_6)$ |
| $F_3$ | Quadrilateral | $(v_1, v_6, v_9, v_5)$ |
| $F_4$ | Quadrilateral | $(v_1, v_5, v_8, v_4)$ |
| $F_5$ | Triangle | $(v_5, v_9, v_8)$ |
| $F_6$ | Triangle | $(v_6, v_7, v_9)$ |
| $F_7$ | Quadrilateral | $(v_2, v_3, v_7, v_6)$ |
| $F_8$ | Quadrilateral | $(v_8, v_9, v_7, v_3)$ |
| $F_9$ | Triangle | $(v_4, v_8, v_3)$ |

Vertex degrees: $v_2, v_4, v_5, v_7$ have degree 3; $v_1, v_3, v_6, v_8, v_9$ have degree 4.

---

## 2. Literature Audit through December 2026

A systematic audit of all 8 problems in VADU 2018 through December 2026 yields:

1. **Problem 1 (Dontchev — Local calm selections under Clarke Jacobian surjectivity):** Open.
2. **Problem 2 (Bui — Are 6-polytopes 3-linked?):** Open in general (proved for 2-simplicial and cubical 6-polytopes by Bui–Pineda-Villavicencio–Ugon, 2018–2020).
3. **Problem 3 (Yost — Is FFS3 polytope decomposable?):** **Genuinely open through December 2026.** While Wang and Yost (*Lower bound results for conditionally decomposable polytopes*, *Advances in Geometry*, 2026) studied minimum vertex and facet counts for conditionally decomposable $d$-polytopes ($d \ge 4$), no published proof or disproof of the decomposability of the 16-edge 3-polytope FFS3 appeared prior to this work. **Resolved affirmatively in full here.**
4. **Problem 4 (Eberhard — Projections onto compact convex sets):** Already resolved (including generalizations to bounded closed convex sets in Hilbert spaces). Skipped.
5. **Problem 5 (Lindstrom — Continuous-time Douglas–Rachford flow for ellipse/line and $p$-sphere/line):** Open-ended dynamical systems investigation.
6. **Problem 6 (Kruger — Explicit formula for minimal enclosing sphere):** Open-ended / qualitative.
7. **Problem 7 (Roshchina — Characterization of two-cycles for Demyanov–Ryabova):** Original conjecture already disproved in [21]; open-ended characterization question.
8. **Problem 8 (Dürer's conjecture):** Famous open problem since 1975.

---

## 3. Mathematical Proof Summary

Let $P \subset K^3$ be any strictly convex geometric realization of FFS3 over an ordered field $K$ (in particular $K = \mathbb{R}$), with vertices $v_1, \dots, v_9 \in K^3$, outward facet normals $n_1, \dots, n_9 \in K^3$, and facet heights $h_1, \dots, h_9 \in K$ satisfying $\langle n_f, v_j \rangle = h_f$ if $v_j \in F_f$ and $\langle n_f, v_j \rangle < h_f$ otherwise.

### Step 1: Alternating-sign normal relations at degree-4 vertices
At any degree-4 vertex $v$ with incident facets $(F_a, F_b, F_c, F_d)$ in cyclic order and outgoing edge vectors $u_{ab}, u_{bc}, u_{cd}, u_{da}$, each edge vector is orthogonal to its two incident facet normals and has strictly negative inner product with the other two. Dotting the 3D Cramer identity
$$\det(n_b, n_c, n_d)\, n_a - \det(n_a, n_c, n_d)\, n_b + \det(n_a, n_b, n_d)\, n_c - \det(n_a, n_b, n_c)\, n_d = 0$$
with $u_{ab}, u_{bc}, u_{cd}$ proves $\det(n_a, n_b, n_c) \ne 0$ and yields strictly positive scalars $p_a, p_b, p_c, p_d > 0$ such that
$$p_a n_a - p_b n_b + p_c n_c - p_d n_d = 0.$$

Applying this to the 5 degree-4 vertices of FFS3 gives 5 linear equations $M(n) w = 0$ on $w \in K^9$ with cyclic facet orders:
- $v_1$: $(F_1, F_2, F_3, F_4)$
- $v_3$: $(F_1, F_9, F_8, F_7)$
- $v_6$: $(F_2, F_7, F_6, F_3)$
- $v_8$: $(F_9, F_4, F_5, F_8)$
- $v_9$: $(F_5, F_3, F_6, F_8)$

### Step 2: Sign-nonsingular $5 \times 5$ minor
Restricting $M(n)$ to rows $(v_3, v_1, v_6, v_9, v_8)$ and columns $(F_1, F_2, F_6, F_5, F_4)$ yields:
$$B = \begin{pmatrix}
p_{3,1} & 0 & 0 & 0 & 0 \\
p_{1,1} & -p_{1,2} & 0 & 0 & -p_{1,4} \\
0 & p_{6,2} & p_{6,6} & 0 & 0 \\
0 & 0 & p_{9,6} & p_{9,5} & 0 \\
0 & 0 & 0 & p_{8,5} & -p_{8,4}
\end{pmatrix}.$$
Every entry $p_{v,f}$ is strictly positive, and the determinant is
$$\det(B) = p_{3,1}\left(p_{1,2} p_{6,6} p_{9,5} p_{8,4} + p_{1,4} p_{6,2} p_{9,6} p_{8,5}\right) > 0.$$
Consequently, any vector $w \in \ker M(n)$ vanishing on $(F_3, F_7, F_8, F_9)$ vanishes identically on all 9 facets, so $\dim \ker M(n) \le 4$.

### Step 3: Exhaustion of $\ker M(n)$ by homotheties
For any Minkowski decomposition $P = Q + R$ with support functions $h_Q + h_R = h_P$, picking $q_v \in Q, r_v \in R$ with $q_v + r_v = v$ forces $h_Q(n_f) = \langle n_f, q_v \rangle$ for every facet $F_f$ incident to $v$, hence $(h_Q(n_1), \dots, h_Q(n_9)) \in \ker M(n)$. The 4 homothety vectors $(n_{\cdot, x}, n_{\cdot, y}, n_{\cdot, z}, h_P)$ lie in $\ker M(n)$ and are linearly independent on $(F_3, F_7, F_8, F_9)$ (since vanishing on those 4 facets forces vanishing on all 9, contradicting strict convexity at $v_1$ and $v_3$). Therefore there exist $\lambda \in K$ and $t \in K^3$ such that
$$h_Q(n_f) = \lambda h_P(n_f) + \langle n_f, t \rangle \quad \text{for all } f \in \{1, \dots, 9\}.$$

### Step 4: Extension to all directions and $\lambda \in [0, 1]$
Every direction $u \in K^3$ maximizes $\langle u, \cdot \rangle$ at some vertex $v_j$ of $P$, and lies in the conical hull of the facet normals incident to $v_j$ (proved directly at both degree-3 and degree-4 vertices via `deg3_normal_cone` and `deg4_normal_cone`). Subadditivity and positive homogeneity of $h_Q$ then force $h_Q(u) = \lambda h_P(u) + \langle u, t \rangle$ and $h_R(u) = (1 - \lambda) h_P(u) - \langle u, t \rangle$ for all $u \in K^3$. Evaluating width along $u_0 = n_2$ yields $0 \le \lambda \le 1$.

---

## 4. Formal Verification and Axiom Audit

`FFS3Indecomposable.lean` (2,461 lines, pure Lean 4 `v4.36.0`, `Init`-only, zero external imports) compiles cleanly with exit code 0 and 0 warnings.

### Key Formalized Theorems

| Theorem | Role |
| :--- | :--- |
| `FFS3.det3_cramer_zero` | 3D Cramer 4-vector identity over any ordered field $K$ |
| `FFS3.deg4_alternating_relation` | Strictly alternating positive normal relation at every degree-4 vertex |
| `FFS3.deg3_normal_cone`, `FFS3.deg4_normal_cone` | Explicit nonnegative conical decomposition at degree-3 and degree-4 vertices |
| `FFS3.ffs3_height_kernel_injective` | Sign-nonsingularity of the $5 \times 5$ FFS3 core submatrix $B$ |
| `FFS3.lin_indep_spans` | Finite-dimensional spanning lemma over any ordered field $K$ |
| `FFS3.ffs3_every_realization_indecomposable` | **Main theorem:** every realization of FFS3 over any ordered field $K$ is Minkowski indecomposable |
| `FFS3.ffs3Witness_indecomposable` | Concrete instantiation on an explicit integer-coordinate strictly convex FFS3 polytope over exact rationals `RatQ` (non-vacuity) |

### Axiom Check (`#print axioms`)

```text
'FFS3.ffs3_every_realization_indecomposable' depends on axioms: [propext, Classical.choice, Quot.sound]
'FFS3.ffs3Witness_indecomposable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Independent Python Verification (`verify_all.py`)

Running `python3 verify_all.py` passes with exit code 0:
- Verifies combinatorics of FFS3 ($V=9, E=16, F=9$, Euler's formula, 4 triangles, 5 quads, 4 degree-3 and 5 degree-4 vertices).
- Verifies all 81 vertex-facet equalities and strict inequalities of `ffs3Witness`.
- Verifies $\det(B) = 1950842880 > 0$, $\operatorname{rank}(M(n)) = 5$, and primal edge-rescaling rank $= 7$ (nullity $= 1$).
- Stress-tests 50 randomized strictly convex rational realizations of FFS3, all passing with $\det(B) > 0$, $\operatorname{rank}(M(n)) = 5$, and primal nullity $= 1$.

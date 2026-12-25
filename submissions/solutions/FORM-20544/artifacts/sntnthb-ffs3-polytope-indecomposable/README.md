# FORM-20544: Resolution of Yost's FFS3 Conjecture (VADU 2018 Open Problem 3)

## Overview

This repository contains a complete, self-contained proof and Lean 4 formalization resolving **Open Problem 3 ("Is FFS3 polytope decomposable?")** from the **Variational Analysis Down Under (VADU 2018) Open Problem Session** (T. H. Bui, S. B. Lindstrom, V. Roshchina, *J. Optim. Theory Appl.* 182 (2019), 430–437; arXiv:1806.01163), proposed by David Yost.

**Main Result (`FFS3.ffs3_every_realization_indecomposable`):**
Every convex 3-polytope $P$ combinatorially isomorphic to the 16-edge combinatorial polytope **FFS3** (over $\mathbb{R}$, and more generally over any ordered field $K$) is **Minkowski indecomposable**: whenever $P = Q + R$ for compact convex sets $Q$ and $R$, there exist $\lambda \in [0, 1]$ and $t \in K^3$ such that $Q = \lambda P + t$ and $R = (1 - \lambda) P - t$.

In particular, FFS3 has **no decomposable geometric realization**, confirming Yost's conjecture and completing the Minkowski decomposability classification of all 3-polytopes with up to 16 edges.

## Proof Idea (Dual Sign-Nonsingularity)

The combinatorial 3-polytope FFS3 has $V = 9$ vertices, $E = 16$ edges, and $F = 9$ facets (4 triangles and 5 quadrilaterals; 4 vertices of degree 3 and 5 vertices of degree 4).

1. **Alternating-sign normal relations at degree-4 vertices.** At each degree-4 vertex $v$ with incident facets $(F_a, F_b, F_c, F_d)$ in cyclic order, dotting the 3D Cramer relation among their outward normals with the 4 incident edge vectors forces strictly alternating signs:
   $$p_a n_a - p_b n_b + p_c n_c - p_d n_d = 0, \qquad p_a, p_b, p_c, p_d > 0.$$
2. **Height-space incidence equations.** For any Minkowski decomposition $P = Q + R$, the support function $h_Q$ of $Q$ is linear on each normal cone $N_P(v)$, so its 9 facet values $(h_Q(n_1), \dots, h_Q(n_9))$ satisfy the 5 linear equations $M(n) h = 0$ corresponding to the 5 degree-4 vertices $v_1, v_3, v_6, v_8, v_9$.
3. **Sign-nonsingular $5 \times 5$ minor.** Extracting the $5 \times 5$ submatrix $B$ of $M(n)$ on rows $(v_3, v_1, v_6, v_9, v_8)$ and columns $(F_1, F_2, F_6, F_5, F_4)$ yields a sign-nonsingular matrix whose determinant is a sum of two strictly positive products:
   $$\det(B) = p_{3,1} \left( p_{1,2} p_{6,6} p_{9,5} p_{8,4} + p_{1,4} p_{6,2} p_{9,6} p_{8,5} \right) > 0.$$
   Hence $\operatorname{rank}(M(n)) = 5$ and $\dim \ker M(n) = 9 - 5 = 4$ for **every** convex geometric realization of FFS3.
4. **Homothety rigidity.** The 4-dimensional space of translations and dilations $\{\lambda h_P + \langle n_\cdot, t \rangle : \lambda \in K, t \in K^3\}$ therefore exhausts $\ker M(n)$. Extending from the 9 facet normals to all directions $u \in K^3$ via the degree-3 and degree-4 vertex normal cones proves $h_Q(u) = \lambda h_P(u) + \langle u, t \rangle$ for all $u \in K^3$ with $0 \le \lambda \le 1$.

## Files

- `FFS3Indecomposable.lean` — Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports) formalization of the complete proof over an arbitrary ordered field $K$, plus a concrete strictly convex integer-coordinate witness `ffs3Witness` over exact rationals `RatQ` establishing non-vacuity.
- `verify_all.py` — Portable Python 3 standard-library script independently verifying the combinatorics of FFS3, the explicit witness `ffs3Witness`, the exact determinant identity for $B$, both dual and primal matrix ranks, and 50 randomized strictly convex rational realizations.
- `REPORT.md` — Full technical report, verbatim problem statement, literature audit through December 2026, theorem inventory, and axiom verification summary.

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean FFS3Indecomposable.lean
python3 verify_all.py
```

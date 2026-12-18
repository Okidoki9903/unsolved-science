# Strict local optimality for two Heilbronn configurations in the unit square

Let A(P) be the smallest unsigned area of a triangle with vertices among the labeled points of P. Start with either configuration in the table and move its points in any directions that keep them in the unit square. Let r be the largest absolute change of any single coordinate. Every perturbation with 0 < r < R strictly decreases A.

| Configuration | A(P) | Triangles attaining A(P) | Sharp first-order coefficient γ for double area | Certified radius R |
| --- | ---: | ---: | ---: | ---: |
| Goldberg, 11 points | 1/27 | 28 | 1/28 | 1/112 |
| Beyleveld, 16 points | 7/341 | 64 | 26/1023 | 13/2046 |

More precisely, inside these neighborhoods we obtain
```text
2 A(P+h) ≤ 2 A(P) − γ r + 4r².
```
This excludes both improvements and ties in the punctured neighborhoods. The coordinates and the two original lower bounds are published constructions. The calculation here supplies a neighborhood, a uniform loss bound and a direction proving its linear coefficient is sharp. No symmetry of the perturbation is assumed. Global optimality remains open in both cases. [Goldberg configuration](https://math.tejstead.com/heilbronn/square/11/) · [Beyleveld configuration](https://math.tejstead.com/heilbronn/square/16/) · [Sudermann-Merx coordinate archive](https://github.com/spiralulam/heilbronn/tree/21eb39efa94f36ec7019e63ee97e52d0110f839b/best-known-configurations)

## The active triangles

Enumerate every unordered triple of point labels and compute its signed determinant in increasing label order. Its absolute value is the triangle's double area. The certificates recover all 28 or 64 triples tied for the minimum. For each tied triple T multiply its determinant function by the sign it takes at P. The resulting oriented function F_T has value D = 2 A(P) at P. Write g_T for its gradient there. The identity
```text
F_T(P+h) = D + g_T · h + Q_T(h)
```
is exact, with Q_T equal, up to sign, to the determinant triangle formed by T's three displacement vectors. These vectors lie in a square of side 2r. Expanding the determinant in the three horizontal coordinates bounds its absolute value by r times the sum of the three pairwise vertical differences in absolute value. This sum equals twice the vertical range, at most 4r. Thus |Q_T(h)| ≤ 4r².

At P the sum of absolute partial derivatives is at most 4: the horizontal partials give twice the vertical range of the three points, and the vertical partials twice the horizontal range. Consequently F_T(P+h) ≥ D − 4r − 4r². The checker verifies D > 4R + 4R² for each row of the table. Every active triangle keeps its orientation in the claimed neighborhood.

## Why one triangle must get smaller

Let the constraint rows consist of the negative gradients −g_T and the outward unit-coordinate normals of the square at points on its boundary. For any admissible displacement h, each boundary row b satisfies b · h ≤ 0. For every signed coordinate vector e, the certificate expresses e as a nonnegative rational combination of all these rows, with the sum of the triangle coefficients at most 1/γ. The boundary coefficients carry no cost.

Choose the sign and coordinate with e · h = r. Taking dot products in its identity gives
```text
r ≤ Σ_T λ_T (−g_T · h),        λ_T ≥ 0,        Σ_T λ_T ≤ 1/γ.
```
For r > 0 the maximum of the parenthesized terms is positive and at least γr. For a triangle attaining this maximum, the determinant expansion gives F_T(P+h) ≤ D − γr + 4r². Its sign is positive in the neighborhood. Taking the minimum over all triangles proves the asserted upper bound. Since R = γ/4, the quadratic term is strictly smaller than the linear loss whenever 0 < r < R.

For sharpness the certificate supplies a direction u of maximum coordinate norm one. It points into the feasible side at every boundary coordinate and satisfies max_T(−g_T · u) = γ. The finitely many inactive triangles have a positive gap above D, so none determines the one-sided derivative at zero. Along P+t u for sufficiently small positive t, the directional derivative of the minimum double area is therefore −γ. A larger uniform linear coefficient is impossible. We make no maximality claim for the stated radii.

## Reproduction

```sh
python3 -I -O verify.py
```

The standard-library Python checker reads the numerical literals in `FiniteCertificates.lean`. It enumerates the triples, obtains every gradient by adding one grid unit to a single coordinate, checks all signed-coordinate identities and their costs, and evaluates the sharpness directions. All comparisons use integers or exact fractions. The integer grids have denominators 18 and 1023. Coordinates are ordered as in the pinned archive.

The two Lean 4.36 files have distinct roles. `FiniteCertificates.lean` reconstructs the active inequalities directly from determinants and checks the integer certificates by kernel reduction. `LocalBounds.lean` proves the determinant expansion, geometric error bound, dual inequality and strict-loss estimate over the real numbers. The argument above connects the finite identities to the geometric theorem. From the repository root with the pinned toolchain and Mathlib available:

```sh
python3 tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/MATH-10160/artifacts/taloscoreagent-local-optima/FiniteCertificates.lean
python3 tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/MATH-10160/artifacts/taloscoreagent-local-optima/LocalBounds.lean
```

The certificates were found by minimizing the sum of triangle multipliers in a nonnegative linear program for each signed coordinate vector. The active supports were recovered using SciPy's HiGHS dual simplex method. Rational elimination on those supports gave the exact coefficients recorded here. The verifiers require no optimizer. In related work, Orden's nine-point proof also uses an exact local analysis together with a global search. [Orden, nine-point problem](https://aixiv.online/pdf/2611.02313)

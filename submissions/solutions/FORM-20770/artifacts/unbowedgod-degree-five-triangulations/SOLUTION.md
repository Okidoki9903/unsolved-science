# FORM-20770, Problem 9: subsets with a triangulation of maximum degree `c`, for `c ≤ 5`

Claim type: **reduction**. The source is a list of 15 separate problems. This file settles Problem 9 for the constants `c ≤ 5` only. It does not settle whether some larger constant works.

## Question

*Open Problems Presented at the 2009 Dagstuhl Workshop on Computational Geometry*, J. Mitchell (session chair and scribe), March 10, 2009, Dagstuhl Seminar Proceedings 09111, doi:10.4230/DagSemProc.09111.4, page 2, verbatim (symbols restored from the PDF text layer):

> **Problem 9 (Mohammad Abam).** Given n points in ℝ², can one find a subset of size Ω(n) that has a bounded degree triangulation? More precisely, for a given constant c, what is the minimum value t such that any set of n points has a subset of t points such that it has a triangulation of maximum degree c?

Read literally, "minimum" would be trivial. The intended quantity is the largest guaranteed size: write `t(n, c)` for the largest `t` such that every set of `n` points in general position has a subset of `t` points with a triangulation of maximum degree at most `c`.

## Result

| Lean theorem | Statement |
| --- | --- |
| `max_degree_five` | for every `n` there are `n` points in general position such that every subset with a triangulation of maximum degree at most 5 has at most `6 (⌈log₂ n⌉ + 1)` points |
| `no_linear_subset` | for maximum degree 5 (hence for every `c ≤ 5`) there is no `ε > 0` such that all sufficiently large point sets in general position have such a subset of size `≥ ε n` |
| `max_degree_four_lower` | every set of more than `4^L` points in general position, `L ≥ 1`, has a subset of `L + 2` points with a triangulation of maximum degree at most 4 |
| `degree_sum` | in any triangulation of a finite set `S` with distinct abscissae, the degree sum is at least `6|S| - 3(u + l)`, where `u`, `l` count the points on the upper and lower hull |

So `⌈log₄ n⌉ + 1 ≤ t(n, 4) ≤ t(n, 5) ≤ 6 (⌈log₂ n⌉ + 1)` for `n ≥ 5`: for `c = 4` and `c = 5` the answer is `Θ(log n)`, and the first question has answer no for these constants. (The chain of inequalities combines the two Lean theorems, and the rounding is elementary. It is not stated as one Lean theorem.)

```lean
structure IsTriangulation (S : Finset Pt) (𝒯 : Finset (Finset Pt)) : Prop where
  subset : ∀ T ∈ 𝒯, T ⊆ S
  card_three : ∀ T ∈ 𝒯, T.card = 3
  nondegenerate : ∀ T ∈ 𝒯, ¬ Collinear ℝ (T : Set Pt)
  empty : ∀ T ∈ 𝒯, ∀ p ∈ S, p ∈ convexHull ℝ (T : Set Pt) → p ∈ T
  disjoint : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, T ≠ T' →
    Disjoint (interior (convexHull ℝ (T : Set Pt))) (interior (convexHull ℝ (T' : Set Pt)))
  cover : (⋃ T ∈ 𝒯, convexHull ℝ (T : Set Pt)) = convexHull ℝ (S : Set Pt)

theorem max_degree_five (n : ℕ) :
    ∃ P : Finset Pt, P.card = n ∧ GeneralPosition P ∧
      ∀ S ⊆ P, ∀ 𝒯, IsTriangulation S 𝒯 → (∀ v ∈ S, degree S 𝒯 v ≤ 5) →
        S.card ≤ 6 * (Nat.clog 2 n + 1)

theorem no_linear_subset :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ P : Finset Pt, N ≤ P.card → GeneralPosition P →
      ∃ S ⊆ P, ε * P.card ≤ S.card ∧
        ∃ 𝒯, IsTriangulation S 𝒯 ∧ ∀ v ∈ S, degree S 𝒯 v ≤ 5

theorem max_degree_four_lower (L : ℕ) (hL : 1 ≤ L) (P : Finset Pt) (hP : GeneralPosition P)
    (hc : 4 ^ L < P.card) :
    ∃ S ⊆ P, S.card = L + 2 ∧ ∃ 𝒯, IsTriangulation S 𝒯 ∧ ∀ v ∈ S, degree S 𝒯 v ≤ 4
```

## Correspondence with the source

* `Pt = ℝ × ℝ`. Convex hulls and interiors are Mathlib's. Both are affine or topological notions, so the choice of norm does not matter.
* `IsTriangulation S 𝒯` is the usual definition of a triangulation of a point set: nondegenerate closed triangles with vertices in `S`, containing no further point of `S`, with disjoint interiors, and covering exactly the convex hull of `S`. Every point of `S` is in the hull, hence in a triangle, hence a vertex of it. Edge-to-edge contact follows from emptiness and is not an extra hypothesis. Since `max_degree_five` is about all triangulations, a weaker definition would only make it stronger. The triangulations built for `max_degree_four_lower` are zigzags of convex polygons.
* `degree S 𝒯 v` is the number of other points of `S` that share a triangle with `v`. Two points share a triangle exactly when they are joined by an edge.
* `GeneralPosition P`: no three points are collinear. The bad set has this property, so degenerate configurations play no role.
* Non-vacuity: `triangle_isTriangulation` (a single triangle, all degrees 2) and `max_degree_four_lower`.
* `no_linear_subset` quantifies over all sufficiently large point sets, so it does not rely on sets with fewer than three points, which have no triangulation.

## Proof idea

*Degree sum, without Euler's formula.* Each point of `S` with hull points vertically above it is the middle vertex (in abscissa) of a triangle that continues above it, and likewise below. A triangle has one middle vertex and lies on one side of it, so there are at least `2|S| - u - l` triangles. Each vertex has at least as many neighbours as incident triangles (assign to a triangle its counterclockwise first edge), so the degree sum is at least three times the number of triangles.

*Point set.* `ES m` is the set of the `2^m` points `(Σ bᵢ 4^i, Σ bᵢ 16^i)` with binary digits `bᵢ`. The second half lies high above the first half, as in the Erdős–Szekeres construction, so caps and cups have at most `m + 1` points. The upper hull of any subset is a cap and the lower hull is a cup, hence `u, l ≤ m + 1` and the degree sum is at least `6|S| - 6(m + 1)`. With degrees at most 5 this gives `|S| ≤ 6(m + 1)`.

*Lower bound.* The Erdős–Szekeres cups–caps theorem (in lexicographic order) gives a convex chain of `L + 2` points, and cutting ears alternately at both ends gives a zigzag triangulation of maximum degree at most 4.

## Prior art and searches

* The ingredients are classical: the average degree of a triangulation of `n` points with `h` hull points is `6 - (6 + 2h)/n`, and Erdős and Szekeres (1935, 1960) give the convex-subset bounds. No source stating the consequence for Problem 9 was found, but the argument is short and may be known to specialists.
* Searches, 2026-11-30: web searches for linear-size subsets with a bounded-degree triangulation, for Abam's problem, and for maximum degree 5 with Erdős–Szekeres sets; OpenAlex search "bounded degree triangulation subset of points" (titles scanned); OpenAlex lists one work citing the problem list, arXiv:2610.10408 on point set alignment (title only; it looks related to Problem 4, not Problem 9). `git grep` over `submissions/` for "bounded degree triangulation": nothing. Related but different: papers on flip graphs of bounded-degree triangulations, bounded-degree plane spanners, and minimum maximum-degree triangulations of a fixed point set.

## Checks

* `tools/lean_check.py`: PASS. Only `propext`, `Classical.choice`, `Quot.sound`.
* An independent Python check (not part of the submission) confirmed the longest caps and cups of `ES m` for `m ≤ 6`, general position for `m ≤ 5`, and the degree-sum inequality on 180 random triangulations of random subsets.

## Scope: what stays open

* Whether some constant `c ≥ 6` allows a linear-size subset, which is the main form of the first question. For `c ≥ 6` the degree-sum argument gives nothing.
* The exact values of `t(n, 4)` and `t(n, 5)`.
* The other 14 problems of the list.

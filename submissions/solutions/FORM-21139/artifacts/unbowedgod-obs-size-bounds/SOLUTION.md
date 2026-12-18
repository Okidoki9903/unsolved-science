# FORM-21139: new lower and upper bounds for |OBS_c| (Section 3, problem 2)

## The question

William Gasarch, *Open Problems About Grid Coloring and The Complexity of Grid Colorings*, SIGACT
News 47(3), 2016, doi:10.1145/2993749.2993758. Text used: the author's copy,
https://www.cs.umd.edu/~gasarch/open/compgrid.pdf.

Section 3 ("Open Problems on Grid Coloring"), item 2, p. 2 of that copy:

> We know that 2√c(1 − o(1)) ≤ |OBS_c| ≤ 2c². Bring these bounds closer together.

The same item, with the same two bounds, is item 3 of Section 9 of Fenner, Gasarch, Glover, Purewal,
*Rectangle Free Coloring of Grids*, arXiv:1005.3750v2, whose Theorems 4.2 and 4.5 prove the two
bounds. Note 4.3 there says about the upper bound: "Based on this (scant) evidence the bound of 2c²
looks like its too large."

This is one item of a list (four items in Section 3, plus three complexity problems in Section 5), so
the submission is a **reduction**.

## What is proved (Lean 4, file `ObstructionSetBounds.lean`)

1. `colorable_iff`: for 1 ≤ r ≤ c−1 and every m, G_{c+r,m} is c-colorable **iff**
   2rm ≤ c(c+r)(c+r−1). Fenner et al. have the "only if" half for this range (Corollary 2.12) and
   color G_{c+r,m} for m = ⌊c/r⌋·C(c+r,2) (Theorem 3.6(2)); they note that this is tight if r
   divides c.
2. `mem_OBS`: (c+r, ⌊c(c+r)(c+r−1)/(2r)⌋+1) ∈ OBS_c for every 1 ≤ r ≤ c−1.
3. `obs_lower`: **2(c−1) ≤ |OBS_c|** for every c ≥ 1 (before: 2√c(1−o(1))).
4. `obs_upper`: for every prime power q ≤ c and every s ≥ 1,
   |OBS_c| ≤ 2( s·c + ⌊c(c−1)/s⌋ + 1 + (c² − q²) ).
5. `obs_upper_primePow`: if c is a prime power, **|OBS_c| ≤ 4c(⌊√c⌋+1)**, so O(c^{3/2})
   (before: 2c²).
6. `obs_upper_all`: for all c ≥ 2, 2|OBS_c| ≤ 3c² + 8c(⌊√c⌋+1), so |OBS_c| ≤ (3/2+o(1))c². This
   uses Bertrand's postulate from Mathlib.
7. `obs_upper_of_prime_gaps` (conditional): if for all large c there is a prime in [c−c^θ, c], with
   θ ≥ 1/2, then |OBS_c| ≤ 12c^{1+θ} for all large c. The case θ = 0.525 is the theorem of Baker,
   Harman and Pintz as quoted by Fenner et al. ("for almost all c, there is a prime between c and
   c − c^0.525"; read here as: for all large c). It would give O(c^{1.525}) for all c. That theorem was not
   read in the original and is **not** formalized here; it is a hypothesis.
8. `main_primePow`, `main_all` bundle finiteness of OBS_c with items 3, 5 and 6. Finiteness is
   proved, so `Set.ncard` really is the number of elements.

Examples from items 3 and 4: 16 ≤ |OBS_9| ≤ 104 (s = 3; old upper bound 162) and
96 ≤ |OBS_49| ≤ 1360 (s = 7; old upper bound 4802).

## Proof in short

*Upper bound.* Count pairs of equally colored cells in each column. Using the tangent line of d(d−1)
at t, every c-coloring of G_{n,m} satisfies m(2tn − t(t+1)c) ≤ c·n(n−1) (`count_bound`). With
n = (s+1)c and t = s this says m ≤ c² + ⌊c(c−1)/s⌋ =: M. OBS_c is an antichain, is symmetric, and has
no element with a side ≤ c. Take an element with n ≤ m. If n ≤ (s+1)c, it is determined by
n ∈ (c, (s+1)c]: at most s·c elements. If n > (s+1)c, then m ≤ M+1, since otherwise G_{(s+1)c,M+1}
would be a colorable proper subgrid; and m > q², because G_{q²,q²} is colorable (affine plane). It is
determined by m ∈ (q², M+1]. Double for n > m.

*Lower bound.* The case t = 1 of the count gives 2rm ≤ c(c+r)(c+r−1). For the converse, list the
edges of K_{c+r} by near-1-factors {x+d, x−d} of Z_{2h+1} (plus a point at infinity if c+r is even).
Repeat the list c times and give the t-th edge the color t + ⌊t/lcm(E,c)⌋ mod c, where
E = C(c+r,2). Each (edge, color) pair occurs once. Cut the list into blocks of length r. In each block
the edges are disjoint and the colors differ. Each block is a column: the r pairs get their colors, the
other c−r rows get the other c−r colors. The thresholds ⌊c(c+r)(c+r−1)/(2r)⌋ strictly decrease for
1 ≤ r ≤ c−1, so every r gives an element of OBS_c with first side c+r and a larger second side, and
its transpose gives another.

## Definitions against the paper

| Paper | Lean |
|---|---|
| Def 1.2: rectangle {(a,b),(a+c₁,b),(a+c₁,b+c₂),(a,b+c₂)} with c₁, c₂ ≥ 1 | two different rows `i ≠ i'` and two different columns `j ≠ j'` |
| Def 1.2: c-colorable: φ : G_{n,m} → [c], no rectangle has all four corners of the same color | `Colorable c n m`: `χ : Fin n → Fin m → Fin c` with `RectFree χ` |
| Def 1.3: properly contained | `n' ≤ n`, `m' ≤ m`, `(n',m') ≠ (n,m)` |
| Def 1.4: OBS_c | `OBS c`, a set of pairs (n,m) |

Lean's naturals include 0. No element of `OBS c` has a side ≤ c (`OBS_lt`), so for c ≥ 1 degenerate
grids play no role. Checks in the file: (3,7) ∈ OBS_2; (4,19), (5,16) ∈ OBS_3;
(5,41), (6,31), (7,29) ∈ OBS_4, in agreement with Theorems 2.1–2.3 of the source. The sizes 3, 8, 16
given there lie within the bounds. The hypothesis of item 7 is checked to be satisfiable (θ = 1). The
construction was also built and tested by a small program for all 2 ≤ c ≤ 12, 1 ≤ r ≤ c−1.

## Prior art and searches (2026-11-30)

* Fenner, Gasarch, Glover, Purewal, arXiv:1005.3750 (v2, 2012, is the last arXiv version): the bounds
  2√c(1−o(1)) and 2c², the affine plane coloring, the counting argument, and the case r | c of item 1.
  These ingredients are theirs. An older draft on Gasarch's page
  (https://www.cs.umd.edu/users/gasarch/TOPICS/sane/grid.pdf) has the same bounds and question.
* Cooper, Fenner, Purewal, *Monochromatic boxes in colored grids*, SIAM J. Discrete Math. 25 (2011):
  bounds obstruction sets in dimension d ≥ 3; for d = 2 it quotes 2c².
* Alm, Miller, arXiv:2611.19635 (November 2026): three dimensions, 2 colors; no bound on |OBS_c|.
* Dybizbański, Dzido, Radziszowski, arXiv:1303.5475, and Collins, Riasanovsky, Wallace, Radziszowski,
  arXiv:1604.01257: Zarankiewicz and bipartite Ramsey numbers; a text search of both shows no
  statement about obstruction sets.
* Semantic Scholar's list of 17 works citing arXiv:1005.3750, its empty list for the column, and web
  and arXiv searches: "obstruction set OBS_c grid coloring ... bounds improved", "obstruction set
  rectangle-free grid colorings number of obstructions", "grid rectangle-free coloring", "bipartite
  Ramsey obstruction grid", and the closed formula of item 1. No improved bound on |OBS_c| and no
  earlier statement of item 1 for all 1 ≤ r ≤ c−1 was found. That is a search result, not a proof of
  novelty.

## Scope and what stays open

* Only item 2 of Section 3. Nothing is claimed about items 1, 3, 4 (OBS_5) or about Section 5.
* The order of |OBS_c| is not determined: it lies between 2(c−1) and O(c^{3/2}) for prime powers.
* For c that are not prime powers the unconditional bound is still quadratic in the worst case, with
  constant 3/2 instead of 2; O(c^{1.525}) for all c needs the Baker–Harman–Pintz theorem.
* The simplified forms are weaker for small c: (5) beats 2c² for prime powers c ≥ 7, and (6) for
  c ≥ 73. Form (4) with the best q and s is below 2c² for every 2 ≤ c ≤ 20000 except c = 2, 3, 6
  (numerical check, not part of the Lean file).

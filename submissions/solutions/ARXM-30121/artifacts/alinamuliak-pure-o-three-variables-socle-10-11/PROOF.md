# Pure O-sequences in three variables: socle degrees 10 and 11 are unimodal

Card: ARXM-30121. Source: J. Migliore, U. Nagel, F. Zanello, "Pure O-sequences: known results,
applications, and open problems", arXiv:1204.5247v2, Section 5, Problem 3, case r = 3.

## Claim

Computer-assisted result. For e = 10 and for e = 11, every nonempty set S of monomials of
degree e in three variables x, y, z has a unimodal h-vector, where h_d is the number of
monomials of degree d that divide at least one element of S (d = 0, ..., e), and unimodal means
there are no indices i < j < k with h_i > h_j < h_k. Consequently every pure O-sequence of socle
degree 10 or 11 in at most three variables, in particular every pure O-sequence of codimension 3
and socle degree 10 or 11, is unimodal. These are exactly the two socle degrees that the survey
(text after Theorem 2.11) lists as the only open cases in codimension 3.

Combined with two earlier results, namely (i) all pure O-sequences of codimension 3 and socle
degree at most 9 are unimodal (Boyle's 2012 thesis, quoted as Theorem 2.11(a) of the survey;
recomputed here as well, so the statement below does not depend on it) and (ii) nonunimodal
pure O-sequences of codimension 3 exist in every socle degree e >= 12 (the family of Boij and
Zanello, arXiv:math/0512198, Example 5.1 and Remark 5.2(i); see Lemma D), this answers the case
r = 3 of Problem 3 in Section 5 of the survey: all pure O-sequences of codimension 3 and socle
degree e are unimodal exactly when e <= 11, so the largest such socle degree is 11.

The computation is exact integer arithmetic. It covers all 2^66 - 1 (e = 10) and 2^78 - 1
(e = 11) generator sets without listing them one by one: it is a dynamic programme over the
cells of the generator set that merges partial choices with identical futures, and its
completeness rests on the arguments written below (Corollary C and Proposition 4), which are
not machine-checked. Two separately written programmes, using different formulations (one works
on the complement of S with "largest triangle" values, the other on S row by row), produce
identical exact fronts for every case they share, and both agree with literal enumeration of
all generator sets for e <= 7. There is no formal proof and no machine-checkable certificate;
reproduction means re-running the supplied code.

## Definitions

- A monomial x^a y^b z^c is the triple (a,b,c); its degree is a+b+c. D_d is the set of the
  C(d+2,2) monomials of degree d.
- For a nonempty S inside D_e, X(S) is the set of all divisors of elements of S. It is a pure
  order ideal of socle degree e (its maximal elements are exactly the elements of S), and every
  pure order ideal of socle degree e in at most three variables arises this way. Its h-vector is
  h_d = |X(S) ∩ D_d| for d = 0..e.
- Unimodal: there are no i < j < k with h_i > h_j < h_k.
- T = D_e \ S is the complement of the generator set.
- Front of (j-1, j, e): the set of componentwise maximal pairs
  (c1, c2) = (h_{j-1} - h_j, h_e - h_j) over all nonempty S inside D_e.

## Reduction to adjacent descents

**Lemma A.** If h_i > h_j < h_k with i < j < k, let m be the least index in [i, j] at which h is
minimal on [i, j]. Then m > i, h_{m-1} > h_m and h_m < h_k.
Proof. h_i > h_j >= h_m gives m > i. The index m-1 lies in [i, j] and is smaller than the least
minimiser, so h_{m-1} > h_m. Finally h_m <= h_j < h_k.

**Lemma B.** For k <= e, the divisors of X(S) ∩ D_k form a pure order ideal of socle degree k
whose h-vector is (h_0, ..., h_k).
Proof. If m in X(S) has degree d <= k, then m | g for some g in S, and there is m' of degree k
with m | m' | g; m' lies in X(S) ∩ D_k. The converse inclusion is clear.

**Corollary C.** If some S inside D_e is nonunimodal, then there are k <= e and 1 <= m < k such
that the front of (m-1, m, k) contains a pair (c1, c2) with c1 >= 1 and c2 >= 1. Hence, if no
front (j-1, j, k) with 2 <= k <= E contains such a pair, every pure O-sequence of socle degree
at most E in at most three variables is unimodal. (Fronts are needed for all k <= E; the
statement for E does not use any published theorem about smaller socle degrees.)

**Lemma D (nonunimodal examples for every e >= 12; Boij-Zanello).** For e >= 12 let S consist of
the 3e monomials of degree e with x-exponent at most 2 together with x^(e-6) y^3 z^3. Then
h_1 = 3 and (h_{e-3}, h_{e-2}, h_{e-1}, h_e) = (3e+1, 3e, 3e, 3e+1), so the h-vector is not
unimodal.
Proof. For d >= 2 there are 3d monomials of degree d with x-exponent at most 2, all in X(S).
The other elements of X(S) are the divisors x^a y^b z^c of x^(e-6) y^3 z^3 with 3 <= a <= e-6;
for fixed a and degree d their number is f(d-a), where f(0..6) = 1,2,3,4,3,2,1 counts the pairs
0 <= b, c <= 3 with b + c = d - a. Hence h_d = 3d + sum of f(d-a) over 3 <= a <= min(e-6, d).
This gives h_e = 3e + 1, h_{e-1} = 3(e-1) + 2 + 1 = 3e, h_{e-2} = 3(e-2) + 3 + 2 + 1 = 3e and,
since e - 9 >= 3, h_{e-3} = 3(e-3) + 4 + 3 + 2 + 1 = 3e + 1. (For e = 9, 10, 11 the same recipe
gives unimodal vectors.) The programme checks the case e = 12 by naive counting.

## Method A: profile dynamic programme on the complement

For p in D_{e-t} write p·D_t = {g in D_e : p | g}, and E_t(T) = #{p in D_{e-t} : p·D_t ⊆ T}.

**Lemma 1.** h_d = C(d+2,2) - E_{e-d}(T).
Proof. A monomial p of degree d is outside X(S) iff no multiple of p of degree e lies in S.

**Lemma 2.** For q = (a,b,c) in D_e and 0 <= t <= c let
Tri(q,t) = {(a+u, b+v, c-u-v) : u, v >= 0, u+v <= t}. Then Tri(q,t) = p·D_t for p = (a,b,c-t),
and (p,t) -> p z^t is a bijection from D_{e-t} onto {q in D_e : c >= t}. Put f(q) = -1 if q is
not in T, and otherwise f(q) = the largest t <= c with Tri(q,t) ⊆ T. Then
E_t(T) = #{q : f(q) >= t} for t >= 0, and for q in T

    f(a,b,c) = 1 + min( f(a+1,b,c-1), f(a,b+1,c-1) ),      with f = -1 outside D_e.

Proof. The triangles are nested in t, which gives the count. For t >= 1,
Tri(q,t) = {q} ∪ Tri((a+1,b,c-1), t-1) ∪ Tri((a,b+1,c-1), t-1): a point with (u,v) != (0,0) has
u >= 1 or v >= 1. So for q in T, Tri(q,t) ⊆ T iff t-1 <= f of both neighbours. For c = 0 both
neighbours are outside D_e and f(q) = 0.

**Lemma 3.** With s = e - j:
c1 = h_{j-1} - h_j = #{q : f(q) = s} - (j+1), and
c2 = h_e - h_j = C(e+2,2) - C(j+2,2) - #{q in T : f(q) < s}.
Proof. By Lemma 1, h_{j-1} - h_j = C(j+1,2) - C(j+2,2) + E_s - E_{s+1} and
E_s - E_{s+1} = #{f = s}. Also h_e = C(e+2,2) - #{f >= 0} and h_j = C(j+2,2) - #{f >= s}.

**Proposition 4 (exactness of the programme).** Process the cells (a,b) of D_e with a
descending and, inside a row, b descending; each cell is put in T or in S. Keep as state the
values g = min(f, s+1) on the broken row {(a,b') : b' >= b} ∪ {(a+1,b') : b' < b}, together with
one bit "every cell so far is in T". Keep per state the table n1 -> min n2, where
n1 = #{f = s} and n2 = #{q in T : f(q) < s} over the processed cells.
(i) Capping is harmless: min(1 + min(u,v), s+1) = min(1 + min(min(u,s+1), min(v,s+1)), s+1), and
    [f = s] = [g = s], [0 <= f < s] = [0 <= g < s].
(ii) The state is sufficient: a later cell (a,b') needs g(a+1,b') and g(a,b'+1), both on the
    broken row; later rows need only the row above. So all future increments of (n1, n2) are
    functions of the state and the future choices.
(iii) Merging is lossless: partial fillings with the same state have the same completions and
    increments; for equal n1 a larger n2 can only give weakly dominated final pairs. Entries
    with different n1 are never merged.
(iv) The empty S (all cells in T) is the unique filling in the states with the bit set and is
    excluded from the result.
(v) Each state also carries the number of fillings it represents; the final total equals
    2^C(e+2,2) in every run, so no filling is lost or counted twice.
There is no symmetry breaking, no bounding and no restriction on T.

## Method B: generator-side row dynamic programme (independent cross-check)

Let R_t(a) be the set of y-exponents of the monomials of X(S) of degree e-t with x-exponent a.
Dividing by z keeps (a,b), dividing by y sends (a,b+1) to (a,b), dividing by x sends (a+1,b) to
(a,b); since a monomial of degree < e lies in X(S) iff one of its three multiples of the next
degree does,

    R_t(a) = ( R_{t-1}(a) ∪ (R_{t-1}(a) shifted down by one) ∪ R_{t-1}(a+1) ) cut to 0..e-t-a.

Choosing the rows of S for a = e, e-1, ..., 0, the tuple (R_0(a), ..., R_s(a)) determines all
later rows of R_0..R_{s+1} given the later choices, and h_{j-1}, h_j, h_e are sums of row sizes.
The programme keeps, per tuple, the reachable partial pairs up to dominance. It shares no code
and no formula with Method A (it works on S, not on T, and never uses triangles).

## What was computed

The single file `pure3_check.c` (plain C11, standard library only, single thread, about 4
minutes and under 3 GB) runs, with assertions:

1. Method A: the exact front of (j-1, j, e) for every 2 <= e <= 12 and 1 <= j <= e-1, with the
   filling-count check (v) in each of the 66 runs.
2. Method B wherever its 64-bit state key fits: all j for e <= 7, j >= 2 for e = 8, j >= 4 for
   e = 9, j = 6..9 for e = 10, j = 7..10 for e = 11, and the control (9,10,12). The fronts must
   equal those of Method A. The remaining cases with e <= 11 are exactly those with
   2j <= e+1, where Hibi's theorem already forbids h_{j-1} > h_j; there the programme checks
   that Method A's front has no pair with c1 >= 1.
3. Brute force from the divisibility definition over all generator sets for e <= 5 (e = 6 with
   `--e6`): fronts equal Method A, no nonunimodal h-vector, Hibi's inequalities
   h_i <= h_j (i <= j <= e-i) hold.
4. Positive control: the Boij-Zanello set of degree 12 has
   h = (1,3,6,10,15,21,28,33,36,37,36,36,37) by naive counting, the front of (9,10,12) contains
   (1,1), and no other front with e <= 12 contains a pair >= (1,1).
5. Main check: none of the 55 fronts with e <= 11 contains a pair >= (1,1). By Corollary C this
   is the claim.

Build and run:

    cc -O2 -o pure3_check pure3_check.c
    ./pure3_check            # 463 checks; last line: ALL CHECKS PASSED; exit code 0
    ./pure3_check --e6       # also brute force over all 2^28 - 1 generator sets of degree 6

The output is deterministic (no timings are printed). Its last lines are

    E fronts checked: 55 (e = 2..11, j = 1..e-1), containing a pair >= (1,1): 0
    ...
    checks run: 463, failed: 0
    ALL CHECKS PASSED

## Who checked what

- Methods A and B in the shipped file were written by one party (two formulations, no shared
  code). Deliberately breaking Method B's recurrence makes the programme exit with failures.
- A second party, who saw neither that code nor its results, wrote a separate row-by-row
  transfer-matrix programme (not shipped; same mathematics as Method B, different code, with a
  second implementation of it in Python). Its exact fronts for all 55 cases with e <= 11 are
  identical to those above. It also ran all 165 triples i < j < k at e = 10 and all 220 at
  e = 11 directly, without Corollary C: none is realisable.
- Literal enumeration of all 2^36 - 1 generator sets of degree 7 was done twice (once by each
  party) and agrees with the fronts; so does an enumeration of all unions of triangles for
  j <= 6 up to e = 12.
- Explicit generator sets attaining all 87 points of the fronts (8,9,10), (7,8,10), (9,10,11),
  (8,9,11) were reconstructed and confirmed by naive divisor counting, so these fronts are not
  over-estimates; random and structured sampling (about 3 x 10^5 sets per e) found no pair
  outside the fronts.
- A third method with no shared mathematics beyond the definition: a constraint model (one
  Boolean per monomial of degrees j-1..e, each lower monomial equal to the OR of its three
  multiples, h_{j-1} >= h_j + 1 and h_e >= h_j + 1) given to the CP-SAT solver of OR-Tools 9.15.
  It reports INFEASIBLE for all eight cases (j-1, j, 10), j = 2..9, and for eight of the nine
  cases (j-1, j, 11), j = 2..10; the case (8, 9, 11) did not finish within its 25-minute limit (no solution found, no infeasibility proof). On the control
  (9,10,12) it finds a nonunimodal set by itself in a few seconds. Solver answers are not
  proof certificates; they are reported as a cross-check only.

## Exact fronts for e = 10

| j | front of (j-1, j, 10): nondominated (h_{j-1} - h_j, h_10 - h_j) |
|---|---|
| 1 | (-2,63) (-1,9) (0,0) |
| 2 | (-3,60) (-2,16) (-1,8) (0,0) |
| 3 | (-4,56) (-3,21) (-2,14) (-1,7) (0,0) |
| 4 | (-5,51) (-4,24) (-3,18) (-2,12) (-1,6) (0,0) |
| 5 | (-6,45) (-5,25) (-4,20) (-3,15) (-2,10) (-1,5) (0,0) |
| 6 | (-7,38) (-6,24) (-5,20) (-4,16) (-3,12) (-2,8) (-1,4) (0,0) (1,-4) |
| 7 | (-8,30) (-7,21) (-6,18) (-5,15) (-4,12) (-3,9) (-2,6) (-1,3) (0,0) (1,-3) (2,-6) (3,-8) (4,-12) |
| 8 | (-9,21) (-8,16) (-7,14) (-6,12) (-5,10) (-4,8) (-3,6) (-2,4) (-1,2) (0,0) (1,-1) (3,-3) (4,-5) (5,-7) (6,-9) (7,-11) (8,-15) |
| 9 | (-10,11) (-9,9) (-8,8) (-7,7) (-6,6) (-5,5) (-4,4) (-3,3) (-1,2) (0,1) (1,0) (2,-1) (3,-2) (5,-3) (6,-4) (8,-5) (9,-6) (10,-7) (11,-8) (12,-9) (13,-10) (14,-11) (15,-12) |

## Exact fronts for e = 11

| j | front of (j-1, j, 11): nondominated (h_{j-1} - h_j, h_11 - h_j) |
|---|---|
| 1 | (-2,75) (-1,10) (0,0) |
| 2 | (-3,72) (-2,18) (-1,9) (0,0) |
| 3 | (-4,68) (-3,24) (-2,16) (-1,8) (0,0) |
| 4 | (-5,63) (-4,28) (-3,21) (-2,14) (-1,7) (0,0) |
| 5 | (-6,57) (-5,30) (-4,24) (-3,18) (-2,12) (-1,6) (0,0) |
| 6 | (-7,50) (-6,30) (-5,25) (-4,20) (-3,15) (-2,10) (-1,5) (0,0) |
| 7 | (-8,42) (-7,28) (-6,24) (-5,20) (-4,16) (-3,12) (-2,8) (-1,4) (0,0) (1,-4) (2,-8) (3,-12) |
| 8 | (-9,33) (-8,24) (-7,21) (-6,18) (-5,15) (-4,12) (-3,9) (-2,6) (-1,3) (0,0) (1,-3) (2,-5) (3,-8) (4,-9) (5,-14) (6,-18) |
| 9 | (-10,23) (-9,18) (-8,16) (-7,14) (-6,12) (-5,10) (-4,8) (-3,6) (-2,4) (-1,2) (0,1) (2,-1) (3,-3) (4,-5) (5,-7) (6,-9) (7,-11) (8,-13) (9,-15) (10,-17) |
| 10 | (-11,12) (-10,10) (-9,9) (-8,8) (-7,7) (-6,6) (-5,5) (-4,4) (-2,3) (-1,2) (0,1) (1,0) (2,-1) (4,-2) (5,-3) (7,-4) (8,-5) (9,-6) (10,-7) (12,-8) (13,-9) (14,-10) (15,-11) (16,-12) (17,-13) (18,-14) (19,-16) |

Reading: at e = 10 the pairs closest to a counterexample are (0,1) and (1,0) at j = 9 and (0,0)
at j = 8; at e = 11 they are (0,1) and (1,0) at j = 10. At e = 12 the pair (1,1) appears, only
at j = 10.

## Relation to earlier work

- Survey, Theorem 2.11(a) (Boyle): socle degree <= 9 in three variables is unimodal. The survey
  states that in codimension 3 the only open socle degrees are 10 and 11. Boyle's thesis was not
  read; the cases e <= 9 were recomputed here and agree.
- Boij and Zanello, arXiv:math/0512198, Example 5.1 and Remark 5.2(i): the nonunimodal example of
  socle degree 12 used above as positive control, and its general-e version (Lemma D).
- Nagel and Petrovic, arXiv:2402.17618, Question 4.2(i), asks for the least socle degree of a
  nonunimodal pure O-sequence in three variables. Under the claim above the answer is 12.
- W. H. Chuang, "Pure O-sequences in four variables are unimodal through socle degree six",
  Zenodo, DOI 10.5281/zenodo.24052129 (8 November 2026, unrefereed), settles the four-variable
  cases with a related computation. As a check of its code it reports that in three variables
  there is no strict end valley h_{e-2} > h_{e-1} < h_e for 9 <= e <= 13. That excludes one
  shape only: it holds at e = 12 as well, where a nonunimodal example (with a plateau,
  h_9 > h_10 = h_11 < h_12) exists. The present result excludes every triple i < j < k at
  e = 10 and 11. This is therefore not the first three-variable computation at these socle
  degrees, but the first one known to us that decides them.

## Limits

- This is an exhaustive exact computation with written correctness arguments, not a
  machine-checked proof; there is no proof certificate that a third-party checker could verify
  without trusting the programme. The agreement of two independently written implementations,
  the brute-force comparisons for e <= 7 and the positive control at e = 12 are the evidence.
- Nothing is claimed for four or more variables, for the type-based questions (Problems 1 and 2
  of the survey), or for level or Gorenstein algebras that are not monomial.

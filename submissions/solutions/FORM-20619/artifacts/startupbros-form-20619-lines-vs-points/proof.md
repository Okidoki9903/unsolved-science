# FORM-20619: at most k+1 construction lines are determined by k >= 3 registration marks

Problem (quoted verbatim from A. Haridis, "Some open problems regarding the number of lines and slopes in arrangements that determine shapes", arXiv:2011.10700, Section 4):

> Conjecture 1. At most k + 1 construction lines are determined by k >= 3 registration marks in the plane.

Definitions used (same paper, Section 1). An arrangement A = (L, P) is a set L of straight lines (construction lines) and a set P of points (registration marks) in the Euclidean plane such that (1) every point of P is an intersection point of at least two lines of L, and (2) any two nonparallel lines of L have a unique point of intersection, and it lies in P. The lines come from the finitely many segments of a shape, so L is finite. Write n = |L| and k = |P|. The conjecture says: if k >= 3 then n <= k + 1.

Status: settled (proved, for finite L). No claim is made about the route the paper suggests ("It is enough to show that an arrangement with k > 5 registration marks is a linear space, if and only if, it is a near-pencil"); that is only a suggested route and is not needed.

Prior work credited: the paper observes the bound for near-pencils, augmented near-pencils and railtracks and cites de Bruijn-Erdos (1948); Lemma 1 below (a finite arrangement of lines, not all parallel and not all concurrent, has a point on exactly two lines) is a known theorem, the sharp dual of the Sylvester-Gallai theorem: J. Lenchner, "On the dual and sharpened dual of Sylvester's theorem in the plane", IBM Research Report RC23411 (2004), who also proves at least 5n/39 such points; R. Purdy and J. W. Smith, arXiv:0910.0286, Theorem 2.4, give an O(n log n) algorithm that finds such a point. The proof of Lemma 1 given here is included so the file is self-contained; it uses a Kelly-style minimal-distance argument (L. M. Kelly's proof of the Sylvester-Gallai theorem, see Aigner-Ziegler, Proofs from THE BOOK, which is the paper's reference [5]). The paper itself says a formal proof of Conjecture 1 is overdue; I did not search the literature further for one.

## Reduction

By rules (1) and (2), P is exactly the set of intersection points of pairs of nonparallel lines of L (a point on two distinct lines lies on two nonparallel lines). Since k >= 3: L is not all parallel (that would give P empty), and L is not concurrent (concurrent lines, n >= 2, give |P| = 1). So the conjecture follows from:

**Theorem.** Let L be a finite set of n >= 3 lines in R^2, not all through one point and not all parallel. Then |P(L)| >= n - 1, where P(L) is the set of points lying on at least two lines of L.

Indeed then k >= n - 1, i.e. n <= k + 1. The bound is attained: n-1 parallel lines plus one transversal have k = n-1 points, so n = k+1 (the railtrack).

Call a point of P(L) *ordinary* if exactly two lines of L pass through it.

## Lemma 1 (an ordinary point exists)

If L is finite, not concurrent and not all parallel, then L has an ordinary point.

Proof. P := P(L) is nonempty (not all parallel). There is a pair (p, l) with p in P, l in L, p not on l: otherwise every point of P is on every line; two distinct lines share at most one point, so |P| = 1 and L is concurrent. Let d > 0 be the minimum of dist(p, l) over all such pairs. Fix a line l that occurs in a minimal pair. Among points p in P with dist(p, l) = d choose one with the smallest coordinate along l (coordinates: l is the x-axis, "left" means smaller x). Let q be the foot of p on l. All lines through p other than at most one are non-parallel to l, and at most one line through p is parallel to l.

Claim (a). If m_a, m_b are two distinct lines of L through p, both nonparallel to l, meeting l at r_a, r_b, then r_a, r_b lie strictly on opposite sides of q. Proof: r_a, r_b are distinct points of P on l (distinct since p is not on l). Suppose they are not strictly on opposite sides; relabel so that |r_a q| < |r_b q| and r_a is on the same closed side of q as r_b (this includes r_a = q). Then |r_a r_b| = |r_b q| - |r_a q| <= |r_b q| < |p r_b| (the last strict because d > 0). The triangle p r_a r_b has area d |r_a r_b| / 2 and also |p r_b| dist(r_a, m_b) / 2, with m_b = line p r_b. So dist(r_a, m_b) = d |r_a r_b| / |p r_b| < d. But r_a is in P, m_b is in L and r_a is not on m_b (m_b meets l only at r_b), contradicting the minimality of d.

Claim (b). At most two lines of L through p are nonparallel to l. By (a): three such lines give three distinct points on l, two of which are not strictly on opposite sides of q (any two of three real numbers a, b, c cannot all straddle zero pairwise).

So the lines through p are: at most two nonparallel to l, at most one parallel to l; there are at least two lines in total. If p is on exactly two lines it is ordinary and we are done. Otherwise p is on exactly three: m_1, m_2 (meeting l at r_1 left of q and r_2 right of q, by (a)) and m_3 parallel to l, at distance d from l.

Consider r_1 = l ∩ m_1, so r_1 is on l and m_1 and lies strictly left of q, so strictly left of p in coordinate along l. Apply the pair (r_1, m_3): r_1 is in P, m_3 is in L, r_1 not on m_3, dist = d, so it is a minimal pair. Every line of L through r_1 other than l (l is parallel to m_3) is nonparallel to m_3; m_1 is one of them and meets m_3 at p. If there were a second one, m_4, then by Claim (a) applied to the pair (r_1, m_3), the meeting point s = m_4 ∩ m_3 lies strictly on the opposite side of the foot of r_1 on m_3 from p; the foot of r_1 on m_3 is directly above r_1, which is left of p, so s is left of that foot, hence strictly left of p. But s is in P with dist(s, l) = d, contradicting that p has the smallest coordinate among such points. Hence the lines through r_1 are exactly l and m_1, and r_1 is ordinary. QED

## Proof of the Theorem

Induction on n. For n = 3: three lines, not concurrent, not all parallel. If two are parallel, the third meets both, giving 2 points; if none are parallel, the three pairwise intersections are distinct points (equal ones would make them concurrent), 3 points. In both cases |P| >= 2 = n - 1.

Let n >= 4. By Lemma 1 there is an ordinary point p = l ∩ m with exactly the lines l, m of L through it (l and m nonparallel). For a line g in L, removing g from L removes from P(L) every point whose only lines are g and one other, in particular removes p if g in {l, m}; no point is added. So |P(L \ {g})| <= |P(L)| - 1 for g in {l, m}.

We show that at least one of L \ {l}, L \ {m} is again non-concurrent and not all parallel (it has n - 1 >= 3 lines). Suppose both fail. The set K of the other n - 2 >= 2 lines is contained in both.
- If L \ {l} is concurrent at z and L \ {m} is concurrent at z', then the >= 2 distinct lines of K pass through both z and z', so z = z'. Then z lies on m (in L \ {l}) and on l (in L \ {m}), so z = l ∩ m = p, and all lines of L pass through p, but p is ordinary and n >= 3: contradiction.
- If L \ {l} is all parallel and L \ {m} is all parallel, then l and m are each parallel to the lines of K (which has a line), so l and m are parallel to each other: contradiction.
- If one is concurrent and the other all parallel, then K consists of >= 2 distinct lines that are all parallel and all through one point: impossible.

So choose g in {l, m} with L' = L \ {g} satisfying the hypotheses. By induction |P(L')| >= n - 2, hence |P(L)| >= |P(L')| + 1 >= n - 1. QED

## Conclusion for the conjecture

For every arrangement (L, P) with finite L and k = |P| >= 3, n = |L| <= k + 1. This settles Conjecture 1 completely (a positive answer). Equality cases include the augmented near-pencil and the railtrack (n = k + 1); the near-pencil has n = k. If infinitely many lines were allowed the question is not the paper's (shapes are finite); that variant is not addressed.

## Mechanical check

`verify_form20619.py` (Python standard library, `fractions.Fraction` and integers only, no floats) checks:
1. Calibration: for k = 3..11 the near-pencil (k lines), augmented near-pencil (k+1 lines) and railtrack (k+1 lines) have exactly k points as in the paper's Section 4.
2. For every subset of the 12 lines ax+by=c with a,b,c in {-1,0,1}, every subset of size 3-4 of the lines with coefficients in {-2..2}, 7000 random subsets of lines spanned by points of 4x4, 5x5, 6x6 lattices, and parallel-class-plus-transversal sets with n up to 39: the bound n <= k+1 holds (no counterexample), and the proof runs literally on each instance: the minimal-distance pair, the claims (a), (b), the three-line case with the leftmost choice (r_1 ordinary), and the induction step (a good deletion exists and removes a point), each asserted.
It reports 221195 exact checks. This script checks the finite cases and reproduces the proof's structure on instances; it is not itself the proof, which is the argument above.

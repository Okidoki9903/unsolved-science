# Longest-edge n-section is not regular in any dimension d ≥ 3, for any n ≥ 2

Claim type: **reduction** (Problem 1 of a list of seven, answered in the negative; most cells of the
table were already settled by others in August–November 2026, see section 4).
Lean file: `LongestEdgeNSection.lean` (namespace `LENSection`).

## 1. The question, verbatim

S. Korotov, Á. Plaza, J. P. Suárez, *Longest-edge n-section algorithms: Properties and open
problems*, J. Comput. Appl. Math. 293 (2016) 139–146, doi 10.1016/j.cam.2015.03.046 (open archive,
read as HTML at <https://www.sciencedirect.com/science/article/pii/S0377042715001995>). Section 4,
"Some open problems":

> 1. Prove that the LE bisection algorithms produce regular families of tetrahedral partitions.
>    Also, prove this result (or demonstrate some degeneracy effects) in dimensions higher than two,
>    and also for values n > 2.
> 2. Derive estimates for the number of similarity classes of simplices produced by the LE n-section
>    algorithms. Some results in that direction for a few particular tetrahedral shapes are reported
>    in [54], [56], [68].

Problems 3–7 (self-improvement of quality, post-processing, data structures, parallelization,
space-filling curves) are not touched.

## 2. What is proved

Below, "both algorithms" are the classical and the conforming LE n-section algorithm of the paper,
started from **any** finite set of nondegenerate d-simplices that contains the given simplex T, with
**any** choice of a longest edge at every step. `Degenerates n T` says that, for both, the maximal
diameter tends to 0 (so one has a *family*, Definition 3) and the family is **not regular**
(Definition 4).

* `open_set_of_three_le`: for all n ≥ 3 and d ≥ 3 there is a nonempty **open** set of d-simplices,
  all nondegenerate, with `Degenerates n T` for every T in it.
* `longest_edge_nsection_not_regular`: for all n ≥ 2 and d ≥ 3 there is a nondegenerate d-simplex T
  with `Degenerates n T`.
* `similarity_classes_infinite` (on Problem 2): for all n ≥ 2 and d ≥ 3 there is a nondegenerate T
  for which the similarity invariant meas_d S/(diam S)^d takes infinitely many values on the
  descendants, for both algorithms and any choices. So no finite estimate of the number of similarity
  classes exists for such T.

```lean
theorem open_set_of_three_le (hd : 3 ≤ d) (hn : 3 ≤ n) :
    ∃ U : Set (Simp d), IsOpen U ∧ U.Nonempty ∧
      ∀ T ∈ U, AffineIndependent ℝ T ∧ Degenerates n T

theorem longest_edge_nsection_not_regular (hd : 3 ≤ d) (hn : 2 ≤ n) :
    ∃ T : Simp d, AffineIndependent ℝ T ∧ Degenerates n T

def Degenerates (n : ℕ) (T : Simp d) : Prop :=
  ∀ 𝒯₀ : Set (Simp d), 𝒯₀.Finite → (∀ S ∈ 𝒯₀, AffineIndependent ℝ S) → T ∈ 𝒯₀ →
    (∀ σ : Rule d, Shrinks (classical n σ 𝒯₀) ∧ ¬ Regular (classical n σ 𝒯₀)) ∧
    (∀ 𝒯 : ℕ → Set (Simp d), 𝒯 0 = 𝒯₀ → (∀ k, ConfStep n (𝒯 k) (𝒯 (k + 1))) →
      Shrinks 𝒯 ∧ ¬ Regular 𝒯)
```

No `sorry`, no extra axioms, no `native_decide` (the finite table of section 5(c) is checked by
`decide +kernel`).

## 3. Definitions against the paper

| Paper | Lean |
|---|---|
| d-simplex: convex hull of d+1 points of R^d not in a hyperplane | `Simp d = Fin (d+1) → EuclideanSpace ℝ (Fin d)` (the vertices), `body T = convexHull ℝ (range T)`, nondegeneracy is `AffineIndependent ℝ T` |
| "split it by n−1 points into n subedges of equal length" | `divPt n P Q m = P + (m/n)(Q − P)` |
| the n subsimplices of S | `child n T i j m`, m < n: vertices i, j are replaced by the m-th and (m+1)-st division point |
| classical: "(I) choose the longest edge in each simplex of a given simplicial partition … (II) split each simplex in the partition into n subsimplices" | `classical n σ 𝒯₀`, where the rule `σ : Rule d` is an arbitrary choice of one longest edge for every simplex at every level |
| conforming: "(I) choose the longest edge ℓ in a given face-to-face simplicial partition … (II) split each simplex S sharing ℓ into n subsimplicies [sic] by hyperplanes passing through one of the above mentioned n−1 points (lying on ℓ) and vertices of S that do not belong to ℓ" | `ConfStep n 𝒯 𝒯'`: some globally longest edge [P, Q] of some member; members without this edge are kept, the others are replaced by their n children |
| Definition 3, "for any ε > 0 there exists 𝒯_h ∈ ℱ with h < ε" | `Shrinks` (stronger: from some level on) |
| Definition 4, "there exists a constant C > 0 such that for all partitions 𝒯_h ∈ ℱ and for all simplices S ∈ 𝒯_h we have meas_d S ≥ C (diam S)^d" | `Regular`, with Lebesgue measure and the metric diameter of `body T` |

A partition is a finite set of simplices with disjoint interiors. The theorems hold for every finite
set of nondegenerate simplices containing T, in particular for every partition that has T as a
member, and for the one-element partition {T} of the polytope T.

Checks that the definitions mean what they should: `iUnion_child` (the children cover exactly the
parent), `vol_child` (each child has 1/n of the volume, so the children do not overlap),
`rule_nonempty` (selection rules exist), `conf_run_exists` (runs of the conforming algorithm exist
from every nonempty finite set of nondegenerate simplices), `child_affInd` (descendants stay
nondegenerate). The open set is shown to be nonempty by explicit simplices, and both instances of
the hypothesis bundle `Engine` are constructed (`engineE`, `engineH`).

## 4. Prior art, and what is new

Preprints are cited as "states that it proves"; apart from what is re-proved in the Lean file, their
proofs were not checked here.

* n ≥ 4: the source itself (Remark 8, citing its [49]) reports that LE n-section with n ≥ 4 applied
  to *any* d-simplex, d > 2, gives minimum interior solid angles converging to zero.
* n = 2, d = 3: S. Korotov, arXiv:2608.23139 (24 Aug 2026) states that it proves degeneration with a
  prescribed choice between two equally long edges.
* n = 2, all d: K. A. Adiprasito, D. Kalmanovich, Y. Solomon, arXiv:2609.08846 (8 Sep 2026) states
  that it proves degeneration with unique longest edges for d = 3 (Theorem 1.2, a word of length 32),
  an open set of 4-simplices (Theorem 1.3), and a face-lifting lemma to higher dimensions (Lemma 3.9).
  S. Korotov, M. Křížek, arXiv:2611.37122 (27 Nov 2026) states a shorter explicit construction for
  every d ≥ 3.
* all n ≥ 2, d = 3, both algorithms: S. Korotov, arXiv:2609.29153 (24 Sep 2026) states that it proves
  degeneration for explicit tetrahedra, with unique longest edges for n ≥ 3. Its Section 10.1 leaves
  the rest open: "A further extension of the present work should therefore focus on the common
  n-section mechanism, particularly trisection, and on explicitly formulated higher-dimensional angle
  conclusions. We leave that investigation outside the scope of this paper."

What was not found anywhere:

1. trisection (n = 3) in dimension d ≥ 4;
2. an open set of degenerating d-simplices for trisection, for any d ≥ 3 (2609.29153 gives explicit
   one-parameter families);
3. one statement for all n ≥ 2, d ≥ 3, for both algorithms, every choice of longest edges and every
   finite initial partition containing T; and any machine-checked proof of any of these results.

Item 1 is not deep once 2609.29153 is known: the waiting argument (section 5(a)) is the lifting idea
of Lemma 3.9 of 2609.08846, carried over from bisection to n-section. The two-cut recurrence behind
items 1 and 2 for n = 3, 4, 5 and the attractor for n ≥ 6 are Korotov's; the word of length 32 for
n = 2 is that of Adiprasito, Kalmanovich and Solomon. Item 2 is where the proof goes beyond them:
it needs stability of the recurrence under perturbation, including perturbations that swap the two
nearly equal longest edges.

Searches (30 Nov 2026): arXiv API ("longest-edge" and trisection; "longest edge bisection"; n-section
and simplices), OpenAlex and Semantic Scholar lists of papers citing the source (18 each, newest:
arXiv:2611.12642 on the normalization of tetrahedral similarity classes), web and paper search for
"longest-edge trisection", "n-section", "higher dimensions", "open set", "degenerate". No second
version of 2609.08846, 2609.29153 or 2611.37122 existed. In this repository, no submission on the
topic under any ID (search of `submissions/` on origin/main for longest-edge, n-section, bisection).

## 5. Proof

**(a) Any choice of edges.** Follow one simplex containing a four-vertex face F. When the edge that
is cut is not an edge of F, at most one end of it is in F; keep the child at that end, so F is
unchanged. F is eventually cut, because the maximal diameter tends to 0 (`wait`). The edge cut at
that moment is a longest edge of the whole simplex, hence of F. The maximal diameter tends to 0
because a new edge has length at most √(1 − (n−1)/n²) times the longest one (`interior_dist`), and
only finitely many edges are longer than that (`classical_small`, `conf_small`).

**(b) n ≥ 3.** Let F = {A, B, C, D} with A near B, and let C, D be measured from the midpoint of AB
by c, w. If |w| exceeds |c|, |w − c| and |c − (1 − 1/n)w| by a margin, the longest edge is AD or BD.
Cut it, and then the other one, each time keeping the piece at D, respectively the last but one
piece. This gives a face of the same kind with (c, w) ↦ (−w/n, c − (1 − 1/n)w) up to an error of
order |A − B|, and A − B is divided by n, whichever of the two edges came first. For 3 ≤ n ≤ 5 the
linear map is n^(−1/2) times a rotation in the norm n|c|² − (n−1)⟨c,w⟩ + |w|², and for n ≥ 6 it has
real eigenvalues −p, −q with p + q = 1 − 1/n, pq = 1/n. In both cases an adapted norm plus a multiple
of |A − B| contracts at the rate s of the face itself, with s > 1/n (`Near.next`). So closeness to
the ideal position persists, which gives the open set, and |A − B|/diam F tends to 0 (`round`,
`engine_not_regular`).

**(c) n = 2.** The table of squared edge lengths α + τβ along the 32 bisections is checked exactly;
at each step the prescribed edge is the only longest one for all 0 < τ ≤ 1, and the last row is the
first one relabelled, with τ replaced by τ/16. The combination p₀ + p₁ − p₂ − p₃ has squared length
529 γτ against diam² ≥ 2048 γ.

**(d) Volume.** If Σλ_i = 0 and |λ_a| = 1, then meas_d T ≤ c_d |Σ λ_i T_i| (diam T)^(d−1), by
Hadamard's inequality (`vol_le`). With λ = (1, −1) on A, B, or (1, 1, −1, −1) on p₀,…,p₃, the
normalized volume of the followed simplices tends to 0 (`not_regular_of`).

## 6. Numerical checks done before the proof

Exact rational simulation of (b) for n = 3, 4, 5 and d = 3, 4, 6, with random extra vertices and
random tie-breaking: 25 rounds each, 45 of 45 runs followed the predicted cuts. For n = 3 and
d = 4, 5, 7: 40 rounds, 30 of 30. The 32-letter word was replayed with exact integers.

## 7. Scope and what stays open

* This does not say that every simplex, or almost every simplex, degenerates for n = 2 or n = 3.
* For n = 2 only one simplex per dimension is given (2609.08846 states an open set for d = 4).
* The angle statements of 2609.29153 and 2611.37122 (failure of the maximum angle condition) are not
  formalized, and neither is the regularity of any special class.
* Problem 2 is answered only in the sense that no finite estimate holds for all simplices. Problems
  3–7 are untouched, which is why this is filed as a reduction.

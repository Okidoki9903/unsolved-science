# FORM-21732: two yes/no questions on USCC_B(X), both answered "no"

Source: S. Uehara, *Spaces of upper semi-continuous multi-valued functions* (in Japanese),
RIMS Kokyuroku 1107 (1999), 24-31,
https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1107-5.pdf (open access).

**Type: reduction.** Section 4 of the paper lists six unnumbered questions. This file answers one of
them (Question A) and the explicit example inside another (Question B). The other questions, and the
general classification, stay open, so the catalog ID is not solved.

## The questions, verbatim (section 4, p. 29)

Question A (introduced by "すなわち次が予想される", "that is, the following is expected", in the part of
the section on non-compact X):

> 問．X が全有界で，局所連結で，完備距離化可能であるならば，USCC_B(X) ≈ ℓ₂ であるか？

("If X is totally bounded, locally connected and completely metrizable, is USCC_B(X) ≈ ℓ₂?")

Question B:

> 問．X がコンパクトだが，局所連結でないとき，USCC_B(X) はどんな無限次元空間と同相になるか？
> 例えば，USCC_B(X) ≈ Σ であるか？
> 上において，Σ = {(x_i)_i ∈ Q | sup_i |x_i| < ∞} である．

("When X is compact but not locally connected, to which infinite-dimensional space is USCC_B(X)
homeomorphic? For example, is USCC_B(X) ≈ Σ? Here Σ = {(x_i) ∈ Q | sup |x_i| < ∞}.")
The English translations are ours. Q = [-1,1]^∞ is the Hilbert cube (p. 24).

## Definitions

(p. 24-25, and the English versions in Fund. Math. 160 (1999) p. 199 and Tsukuba J. Math. 24 (2000)
p. 70.) USCC_B(X) is the space of bounded upper semi-continuous multi-valued functions X → ℝ whose
values are nonempty closed intervals. A function is identified with its graph, a closed subset of
X × ℝ, and the topology is given by the Hausdorff metric ρ_H of ρ((x,y),(x',y')) =
max{d(x,x'), |y-y'|}.

## Results (file UeharaUSCC.lean)

* `exists_counterexample_ell2` (Question A: **no**). Let X be the curve
  {(x, |sin(1/x)|) : 0 < x < 1} with the metric of the plane. X is totally bounded, locally connected
  and completely metrizable; it is also connected, non-compact, and homeomorphic to (0,1). USCC_B(X)
  is not locally connected, so it is not homeomorphic to ℓ₂ (nor to any other locally connected
  space). Because X is connected and non-compact, the answer does not depend on whether the question
  tacitly assumes those two properties.
* `USCCB_not_homeomorph_sigma` (the Σ in Question B: **never**). For every nonempty compact metric X,
  locally connected or not, USCC_B(X) is not homeomorphic to Σ. This is proved for three readings of
  Σ, see below.
* `uehara_section4_answers` states both together, in the form of the questions.

### Idea, Question A

Write points of X by the parameter u = 1/x > 1. On the arc of |sin u| with sin u > 0 (even arcs) let
f_A have the value min(1, 2 sin u), and on the odd arcs let f_A = 0. Let f_B^k be f_A with the k-th odd
arc switched to the profile of an even arc. Arcs far out are very close to each other, so the graph of
f_B^k is within 1/(k+1) of the graph of f_A. If φ is within 1/4 of f_A, then at the top of each arc φ
has only values near 0 or near 1, and since its value there is an interval it is on one side of 1/2.
"Below 1/2 at the top of arc k" and "above 1/2 at the top of arc k" are both open conditions on φ, so
they split every small neighbourhood of f_A which contains f_B^k.

### Idea, Question B

For compact X the graphs of elements of USCC_B(X) form a G_δ set in the complete space of closed
subsets of X × ℝ: being bounded is an open condition, missing a vertical line is an F_σ condition on
bounded sets, and having a vertical gap is an F_σ condition (by projection along compact sets). So
USCC_B(X) is a Baire space. Σ is a countable union of closed nowhere dense subsets of itself.

## Lean definitions against the paper

| Paper | Lean |
| --- | --- |
| metric space X | `[MetricSpace X]` |
| u.s.c.: {x : φ(x) ⊂ U} open for each open U | field `usc'` |
| values nonempty compact connected subsets of ℝ | fields `nonempty'`, `compact'`, `connected'` |
| ∪φ(x) bounded | field `bounded'` |
| φ ↔ closed graph in X × ℝ | `graph`, `isClosed_graph`, `toCloseds`; `range_toCloseds` proves that u.s.c. and "closed graph" give the same objects |
| ρ_H with the max metric | `edist` induced from Mathlib's Hausdorff `edist` on `Closeds (X × ℝ)`; `edist_ne_top'` proves that it is finite, so it is a genuine metric |
| X totally bounded / locally connected / completely metrizable | `TotallyBounded univ` / `LocallyConnectedSpace` / `IsCompletelyMetrizableSpace` |
| ℓ₂ | `lp (fun _ : ℕ => ℝ) 2` |
| Σ as printed, in Q = [-1,1]^∞ with sup abs(x_i) < ∞ | `SigmaPrinted` (as printed this is all of Q) |
| Σ as the radial interior {x ∈ Q : sup abs(x_i) < 1} | `SigmaRadial` |
| Σ as {x ∈ ℝ^∞ : sup abs(x_i) < ∞} | `SigmaLinear` |
| homeomorphic | `Nonempty (_ ≃ₜ _)` |

The printed definition of Σ looks like a misprint, because sup|x_i| ≤ 1 holds for every point of Q.
The two usual meanings are both covered, and so is the printed one (there USCC_B(X) is not compact,
because it contains all constants).

Non-vacuity: `exists_compact_not_locallyConnected` (the Cantor space) shows that the case of Question B
occurs. In Question A all hypotheses are proved for the explicit space.

## Prior art

* K. Sakai, S. Uehara, *Spaces of upper semicontinuous multi-valued functions on complete metric
  spaces*, Fund. Math. 160 (1999), 199-218 (main theorem, p. 200 Example and §1 read; the rest keyword-searched). The Example on p. 200, the subspace
  ℝ × {0} ∪ ⋃ {n, n+2⁻ⁿ} × I of the plane, has USCC_B(X) not locally connected. **The mechanism used
  here for Question A (switching the value on one of two nearby pieces) is the mechanism of that
  Example.** That space is complete and not totally bounded, so it does not answer Question A. The
  main theorem there (X complete, non-compact, uniformly locally connected) gives non-separable
  spaces. Corollary 1.3: USCC_B(X) is complete if X is complete and locally connected.
* K. Sakai, S. Uehara, *... on separable metric spaces*, Tsukuba J. Math. 24 (2000), 69-80 (read in
  full text). Theorem 1: USCC_B(X) ≈ Q × [0,1) iff X is infinite, locally connected and compact.
  Corollary 1: if X is completely metrizable, non-compact and admits a metric with Property S, then
  for some admissible metric USCC_B(X) ≈ ℓ₂. Neither question is answered there.
* S. Uehara, *... which are absolute retracts*, Bull. Pol. Acad. Sci. Math. 51 (2003), 319-328.
  **Only the zbMATH review (Zbl 1045.57009) was read, not the paper.** According to the review
  it characterizes, for complete X, when USCC_B(X) is an AR, and shows that it is an AR for compact X.
  A complete totally bounded space is compact, so that criterion does not decide Question A. Whether
  the text contains a remark on Σ could not be checked.
* S. Uehara's 1999 Tsukuba thesis: only the published summary was read. It mentions neither question.

Searches (1 December 2026): web searches for the titles, for the authors, for "USCC_B", "upper
semi-continuous multi-valued functions" with ℓ₂ / Hausdorff metric / totally bounded / not locally
connected, in English and Japanese; zbMATH Open API (all items by the author); Crossref; arXiv API;
Semantic Scholar citations of the Tsukuba paper (none listed); KAKEN reports of project 14540059. No
answer to either question was found. OpenAlex search was over its daily limit, Project Euclid answered
with a bot challenge, and MathSciNet is not open, so none of these three was searched.

## Scope: what stays open

* Question B proper: which space USCC_B(X) is, for X compact and not locally connected.
* When USCC_B(X) is homeomorphic to ℓ₂, or to a non-separable Hilbert space; whether the hypotheses of
  Theorem 8 of the paper can be weakened; compactifications of C(X) for X not locally connected; the
  version with convex values in a normed space; and problems 3-5 of section 1.
* A corrected form of Question A, for example with a uniform condition on the metric, is not treated.

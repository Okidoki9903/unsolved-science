# Vempala's convex-partition conjecture (Conjecture 26) is false

## Target

S. S. Vempala, *Recent Progress and Open Problems in Algorithmic Convex Geometry*, FSTTCS 2010 (the source
of FORM-20128), Section 3.4:

> "We state here a strong version of a conjecture related to localization, which if true implies the KLS
> hyperplane conjecture. **Conjecture 26.** Let f be a logconcave density function and P be any partition of
> R^n such that each part is convex. Then there exists a constant C such that
> Σ_P σ_f(P)² π_f(P) ≤ C σ_f², where σ_f² is the largest variance of f along any direction and σ_f(P)² is
> the largest variance of f restricted to the set P. We have already seen that the conjecture holds when f is
> a Gaussian with C = 1."

**Reading of the quantifier.** Taken word for word, "then there exists a constant C" after "let f and P be"
would be empty. The source says that the conjecture implies KLS and names one C for all Gaussians, so C is a
universal constant. That is the statement refuted here; the weak reading is not used.

## Result

**Conjecture 26 is false.** In every dimension n ≥ 2 there are an isotropic logconcave density (σ_f² ≤ 1) and
a partition of R^n into ⌊n/2⌋ + 1 convex parts, made by ⌊n/2⌋ successive hyperplane cuts, with

    Σ_P σ_f(P)² π_f(P) ≥ (log ⌊n/2⌋)² / 12.

So no universal constant exists, and the best constant in dimension n grows at least like log² n. It stays
false if f is required to be isotropic and P is required to come from finitely many hyperplane bisections,
which is how localization produces partitions.

**A second published question.** Lee and Vempala, *The Kannan–Lovász–Simonovits conjecture* (2018,
arXiv:1807.03465), end Section 3.3 with: "As far as we know, the bounded operator norm property might be true
for any needle decomposition! [...] Let P be a partition of an isotropic logconcave density p in R^n by
hyperplanes. Is it true that there always exists a subset of parts Q ⊂ P such that (1) p(Q) ≥ c and
(2) Var(P) ≤ C for each P ∈ Q?" **No**: for all c, C > 0 there is an example in which the parts with largest
directional variance ≤ C have total mass < c.

(The parts here are not thin. Cutting each P_j further with hyperplanes parallel to e_{2j} − e_{2j+1} turns it
into needles on which x_{2j} is still uniform on [−1, s−1], s ≥ T, so the same holds for needle decompositions.
This remark is not formalized; the Lean statement is about partitions by hyperplane cuts, as the question is worded.)

Neither statement says anything against KLS itself: the density below is a product measure and satisfies KLS.

## Proof

Let f be the product of n copies of the density e^{-(t+1)} on [-1, ∞). It is logconcave with mean 0 and
covariance I. Let T ≥ 0 and let m ≤ n/2. For j = 0, ..., m−1 put s_j = x_{2j} + x_{2j+1}. Cut with the
hyperplanes s_j = T − 2 one after the other, and continue cutting only the side s_j < T − 2. The parts are

    P_j = {s_i < T−2 for i < j, s_j ≥ T−2}   (j < m),       R = {s_i < T−2 for all i < m},

all convex.

*Long parts.* The other conditions in P_j do not involve x_{2j}, x_{2j+1}. Given s_j = s − 2 with s ≥ T, the
coordinate x_{2j} is uniform on [−1, s−1], so for every real c

    ∫ (x_{2j} − x_{2j+1} − c)² = s³/3 + c² s ≥ (T²/3) · s     (unnormalised, over that fibre).

Hence the variance of f restricted to P_j in the unit direction (e_{2j} − e_{2j+1})/√2 is at least T²/6.

*Little is left over.* On R every x_{2j} is below T − 1 almost surely, so π_f(R) ≤ (1 − e^{−T})^m ≤ exp(−m e^{−T}).

With m = ⌊n/2⌋ and T = log m this gives π_f(R) ≤ 1/e < 1/2 and the bound (T²/6)(1/2) = T²/12. For the
Lee–Vempala question take T² > 6C and m > e^T log(1/c). ∎

## Lean

`ConvexPartitionVariance.lean` (Lean 4.36.0, Mathlib v4.36.0). Densities are functions on `EuclideanSpace ℝ (Fin n)`,
π_f is Lebesgue measure with density f, σ² is the supremum over the unit sphere of Mathlib's `evariance`
(values in [0, ∞], so nothing is lost to non-integrability), and f restricted to P is `ProbabilityTheory.cond`.

| Statement | Theorem |
|---|---|
| Conjecture 26 fails (finite measurable convex partitions) | `AlgConvexGeom.conjecture26_false` |
| It fails for isotropic f and successive hyperplane cuts | `AlgConvexGeom.conjecture26Cuts_false` |
| Lower bound (log ⌊n/2⌋)²/12 in every dimension n ≥ 2 | `AlgConvexGeom.weightedVar_lower` |
| Lee–Vempala question: no | `AlgConvexGeom.leeVempalaQuestion_false` |
| The density is logconcave / isotropic | `isLogConcaveDensity_f₀`, `isIsotropic_f₀` |
| Cells of a cut tree form a convex partition | `isConvexPartition_cells` |
| Mass of all thin parts ≤ exp(−m e^{−T}) | `main_construction` |

Check: `python tools/lean_check.py submissions/solutions/FORM-20128/artifacts/unbowedgod-convex-partition-variance-refuted-lean4/ConvexPartitionVariance.lean`
(passes; axioms propext, Classical.choice, Quot.sound only).

## Prior art and scope

* Klartag and Lehec, *Isoperimetric inequalities in high-dimensional convex sets* (arXiv:2406.01324), Prop. 65,
  use the same product-exponential measure to show that E‖Cov(X | X + √s G)‖ is unbounded at s ≈ log n. That is
  an obstruction for stochastic localization (Gaussian tilts), not for convex partitions, and does not mention
  Conjecture 26 or the 2018 question. It is the closest known result we found.
* The 2025 survey of Kook and Vempala (arXiv:2512.10848) does not list Conjecture 26 as settled. KLS itself was
  announced as proved by Bizeul, Klartag and Lehec in October 2026 (arXiv:2610.05474); this is consistent with the
  present result, since Conjecture 26 is strictly stronger than KLS. We found no earlier refutation (search on
  2026-11-30); we cannot exclude an unindexed remark.
* Not addressed: the other problems of the survey (volume from samples, reflection walk, learning polytopes, ...),
  the exact growth rate of the best constant (only a log² n lower bound is proved), and existence of *some* good
  needle decomposition (only the claim for *every* partition is refuted).

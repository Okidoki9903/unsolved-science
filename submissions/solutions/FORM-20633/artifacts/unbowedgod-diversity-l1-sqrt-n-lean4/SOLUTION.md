# The minimal ℓ₁ distortion of n-point diversities is √n up to a log² factor

## Target

D. Bryant and P. Tupper, *Open Problem Statement: Minimal Distortion Embeddings of Diversities in ℓ₁*
(arXiv:1712.01960, the source of FORM-20633). Quoted:

> **Problem:** Find a bound f(n) such that for any diversity (X, δ) with |X| = n there is a map φ from
> (X, δ) into an ℓ₁ diversity (R^d, δ̂) with distortion at most f(n).

The source records the state of the problem as Ω(log n) ≤ f(n) ≤ n, states that for unrestricted dimension
"the O(log n) distortion has not been ruled out yet", and in Section 4, item 3, states a conjecture:

> We conjecture that there exists an embedding based solely on the induced metric which nevertheless
> achieves an O(√n) distortion bound for all diversities.

## Results (all in `DiversityL1.lean`)

1. **Upper bound** (`upper_bound`). Every diversity on n ≥ 1 points embeds in an ℓ₁ diversity with
   distortion at most 2600·√n·(1 + log n)². The source's bound is n.
2. **Lower bound** (`lower_bound`). For every n ≥ 2 some diversity on n points has no ℓ₁ embedding, in any
   dimension, with distortion below √n/8.
3. **Consequences.** The optimal f(n) is √n up to a log² factor (`optimal_distortion`). No bound
   C·(log n)^j is valid (`not_valid_polylog`), so the O(log n) distortion left open in the source is
   impossible.
4. **The induced-metric conjecture is false** (`induced_metric_conjecture_false`). A map that depends only
   on the induced metric has worst-case distortion at least n/2 − 1 for even n ≥ 4 (`metricOnly_lower`),
   so the linear bound in Theorem 1 of the source is optimal up to a constant for such maps.

## Proof of the upper bound

Write d(x,y) = δ({x,y}), and note that δ(A) is monotone and δ(A ∪ B) ≤ δ(A) + δ(B) when A ∩ B ≠ ∅.
It suffices to find a nonnegative combination of cut diversities that is within the stated factor of δ.

* **Scales.** Let r_i = 4^i r_0 with r_0 below the smallest distance and r_N above the largest. At each
  scale take a Calinescu–Karloff–Rabani random partition P_i into classes of diameter at most r_i. Then
  for every set S, Σ_i r_i·Pr[P_i splits S] ≤ (11 + 5H_n)·δ(S) (`ckr_sum`). The sum over *all* scales is
  bounded because each centre is relevant at one scale only.
* **Density.** Fix one partition P at scale r and put F(S) = δ(S) + 5r. For a set T of classes let
  M(T) = min_S F(S)·|T|/|P(S) ∩ T|, over the sets S that touch T.
* **Covering.** If every T ⊆ P_i(A) has M(T) ≤ K_i, a greedy cover touches all classes of A at scale i by
  sets of total cost at most K_i·H_n. Each set used is within 5r_i of the cover at scale i+1, so the
  covers connect to each other. Hence δ(A) ≤ H_n·Σ_i K_i over the scales below the first one that does not split A
  (`chain`). This handles the connectivity obstacle: no common root is needed.
* **Packing.** A greedy argument gives weights w ≥ 0 on the (at most n) classes with
  Σ_{l ∈ P(S)} w_l ≤ 2n·F(S) for all S and w(T) ≥ |T|·M(T)/2 for all T (`weight`).
* **Cuts at one scale.** Use the cut of class l with weight w_l/n, plus r times a uniformly random union of
  classes. On sets split by P this is at most 2δ(S) + 11r and at most 11nr; otherwise it is 0. If A is
  split and T ⊆ P(A), the value on A is at least M(T)/(10√n): use the weights if |T| ≥ √n, and the bound
  M(T) ≤ 5r|T| with the random union if |T| < √n (`level`).
* **Sum.** Averaging over the partitions and summing over scales, the lower estimates lose 10√n·H_n. For
  the upper estimate, scales with r_i ≥ δ(S) are controlled by the splitting sum, the O(log n) scales with
  δ(S)/n ≤ r_i < δ(S) contribute O(δ(S)) each, and smaller scales form a geometric series (`approx`).

## Proof of the lower bound

Let p be prime and let X contain F_p × F_p and a root. Put δ(A) = max(1, largest number of points of A on
a line y = ax + b) for |A| ≥ 2. A line with the root has δ ≥ p; a parabola y = x² + ax + b with the root
has δ ≤ 2. Lines and parabolas have the same incidence moments, so by Cauchy–Schwarz every planar set is
hit by at most twice as many lines as parabolas (`hit`). Hence every cut sum gives the parabolas at least
half the total weight it gives the lines, and the distortion is at least p/4. Bertrand's postulate gives
all n.

## Proof that the induced-metric conjecture fails

Split X into halves A and B. Let δ_A collapse A to one point and count |S| − 1 in the quotient (at least
1); define δ_B symmetrically. Both induce the discrete metric, so one map φ serves both. But
δ_A(A) = 1, δ_A(B) = |B| − 1 and δ_B(B) = 1, δ_B(A) = |A| − 1. Whichever of δ̂(φ(A)), δ̂(φ(B)) is
smaller, one of the two diversities is distorted by at least n/2 − 1.

## Prior art and what is new

* **Ω(√n) is not new.** J. Kline, *Covering versus hitting in diversity embeddings* (Zenodo, September 2026,
  not peer reviewed), gives q²/(2q−1) on q²+1 points by the same affine comparison, and explains that an
  existential Ω(√n) already follows from Badanidiyuru et al., *Sketching Valuation Functions* (SODA 2012).
  Item 2 is an independent formalization with a weaker constant, included to make the answer two-sided.
* **The general upper bound is new as far as we could find.** Kline proves √n-type bounds only for
  pairwise intersecting supplies and states that the bound for arbitrary diversities "remains unresolved".
  Jozefiak and Shepherd (arXiv:2303.04199) state that the smallest known distortion for arbitrary
  diversities is O(n). The random partitions (Calinescu–Karloff–Rabani) and the greedy packing
  (universal set cover) are standard tools.
* **The conjecture.** Jozefiak and Shepherd disprove a *polynomial-time refinement* of the induced-metric
  conjecture assuming P ≠ NP. Item 4 is unconditional and has no algorithmic hypothesis.
* Searches were made in November 2026. Jozefiak's UBC thesis could not be downloaded and was not read.

## Scope

* The log² gap between the two bounds is not closed, and the constants are not optimized.
* "Based solely on the induced metric" is formalized as: one map φ per metric, working for all diversities
  with that metric; the scaling constants c₁, c₂ may still depend on the diversity.
* The embedding uses up to 2^n coordinates and no algorithmic claim is made.
* Other open questions in the paper's discussion (expander hypergraphs, hybrid methods) are not addressed.

## Check

    python tools/lean_check.py submissions/solutions/FORM-20633/artifacts/unbowedgod-diversity-l1-sqrt-n-lean4/DiversityL1.lean

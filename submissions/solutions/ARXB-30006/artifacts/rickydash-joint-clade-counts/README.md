# How do counts of different clade sizes fluctuate together?

In a critical beta-splitting evolutionary tree, an unusually large number of two-species clades tends to coincide with fewer three-species clades. At 4,098 leaves their model correlation is **−0.276**. In the large-tree limit we rigorously enclose the correlation between **−0.306 and −0.238**. Treating these two counts as independent would discard a genuine feature of the model.

We give a joint Gaussian limit for the entire sequence of clade-size counts, with an explicit covariance formula that works at finite tree sizes and in the limit. Aldous and Janson posed this joint-distribution question as Open Problem 9. Earlier work proved Gaussian limits for individual counts. [Original problem](https://arxiv.org/abs/2303.02529v3) · [Individual-count theorem](https://arxiv.org/abs/2505.24821v3)

| Quantity | At 4,098 leaves | Certified large-tree interval |
|---|---:|---:|
| Variance of two-tip count divided by tree size | 0.051617 | (0.051615, 0.053139) |
| Variance of three-tip count divided by tree size | 0.051269 | (0.051267, 0.052790) |
| Covariance of those counts divided by tree size | −0.014180 | (−0.015703, −0.012656) |
| Correlation of those counts | −0.275640 | (−0.306, −0.238) |

Endpoints are rounded outward. The finite tree size matches the molecular mammal sampling used in an accompanying empirical study. Every value on this page concerns random trees drawn from the stated model. [Finite covariance matrix for sizes 2–8](results/finite-example.csv) · [Certified intervals](results/certified-covariances.json)

When the counted leaf sizes grow on the scale $\sqrt{n\log n}$ in a tree with $n$ leaves, their counts have independent Poisson limits, even for adjacent sizes. Larger expected counts give independent Gaussian fluctuations after scaling each count by the square root of its mean. At 128 leaves the exact joint law for sizes 14 and 15 is about 0.10314 in total variation from its independent Poisson approximation. [Growing-size theorem, finite comparisons and replay](./growing-counts.md)

## What the proof establishes

1. A recursion gives the full finite probability distribution. A separate finite sum gives each covariance directly.
2. When clade counts are centered at their limiting mean per leaf and divided by the square root of tree size, the infinite vector converges to a Gaussian random element in the unweighted space of square-summable sequences. The full covariance matrices converge in trace norm. The proof controls the counts of all large sizes together.
3. Every fixed bounded weighting of clade sizes has a scalar Gaussian limit. Its variance is positive unless all sizes have the same weight. Equal weights count the exactly n−1 internal nodes.

At each split we calculate the change in the expected final count profile. These changes form a martingale. The chance that a tagged leaf exits its current range of sizes yields a summable bound on the uncertainty left in the large-size tail. The proof credits the published occupation and monotonicity results it uses. [Derivation and scope](proof.md)

## Verification

- Exact rational joint-profile distributions through 13 leaves reproduce 364 finite covariance entries. An independent calculation uses the probability that a tagged leaf visits each ancestral size.
- Arb ball arithmetic encloses 65,536 terms of the limiting covariance sum at 128-bit precision. A proved bound controls every omitted term. This certifies the negative sign and the displayed intervals.
- Lean 4.36 and Mathlib 4.36 check finite summation by parts, a survival-probability bound, and the characterization of deterministic split scores. The full Gaussian convergence argument is given in the written proof.
- A second run reproduced all three result files byte for byte.

Install the pinned Python packages and run from this directory.

```sh
python -m pip install -r requirements.txt
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python finite.py replay
python certify.py replay
```

With the catalog’s pinned Lean environment, compile JointCounts.lean using the repository’s Lean checker. [Exact enumeration receipt](results/exact-checks.json) · [Lean lemmas](JointCounts.lean)

For counts at growing sizes and the number of distinct sizes present, the companion proofs include replay commands, finite distributions and their independent checks. [Growing-size counts](growing-counts.md) · [Size diversity and multiplicities](size-spectrum.md)

The smallest leaf count absent from all clades grows as a power of one half, with explicit upper and lower probability bounds. At 128 leaves its exact median is 14. A growing-window coupling also gives the typical lengths of runs of consecutive present or absent sizes. [Proof and finite results](./first-absent.md)

At 1,024 leaves the model averages 103.5882 distinct internal clade sizes. The leading estimate is 82.3282, and a proved logarithmic correction raises it to 105.2704. A marginal Poisson error bound gives corrections for all expected multiplicities. [Proof, finite comparisons and replay](./diversity-correction.md)

The first absent clade size divided by the square root of the leaf count converges to √6/π. Its centered fluctuations have a reflected Gumbel limit, and its standard deviation is asymptotic to √n/log n. Two calculations certify finite-tree medians of 19, 27 and 36 at 256, 512 and 1,024 leaves. [First-gap proof and finite comparisons](./gap-limit.md)

The standard deviation of the number of represented sizes has power exponent one quarter. At 256 leaves the mean is 47.42052 and the standard deviation is 3.78094. Revealing individual splits bounds the variance above, and local changes involving two pendant leaves bound it below. [Proof, logarithmic bounds and finite covariance sums](./diversity-variance.md)

The quarter-power exponent also describes the interquartile width and typical deviations from the mean. Independent local choices make the diversity nearly uniform modulo every integer of order smaller than $n^{1/4}/(\log n)^{3/4}$. Exact finite laws check how much smoothing occurs at 16, 20 and 24 leaves. [Concentration proof and rational distributions](./diversity-concentration.md)

In an individual random tree, the fraction of represented clade sizes occurring once is 1/2 plus a first correction of 1/(2 log n). For sizes occurring twice the first term beyond 1/8 is 1/(8 (log n)²). The expansions hold in every fixed moment norm. Independent enumeration checked 67,390 finite topologies, and certified ordinary singleton means exceed one half at 64, 128 and 256 leaves. [Random fractions, finite checks and proof](./multiplicity-ratios.md)

The full empirical multiplicity distribution in one tree differs from its limiting law by 1/(2 log n) to leading order in every fixed moment norm. A second-order coefficient and weighted expansions control rarer multiplicities. Exact calculations give a mean distance of 0.34756834 at 22 leaves, and an independent enumeration reproduced the finite laws. [Full-profile proof and exact replay](./realized-profile.md)

When a size is sampled in proportion to the square root of its multiplicity, its logarithmic size has a continuous limiting distribution and its standardized count has an independent normal limit. Large clades contribute to its first absolute moment, which tends to 2.62631169. The proof also gives the first correction for powers approaching one half and independent checks on finite trees. [Critical sampling and replay](./critical-sampling.md) · [Moment proof and finite path identity](./critical-moments.md)

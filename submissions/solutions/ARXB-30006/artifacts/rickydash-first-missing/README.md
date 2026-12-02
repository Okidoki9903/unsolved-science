# Smallest missing clade in a critical beta-splitting tree

Which branching pattern is the first to be absent when patterns are inspected in order of leaf count? For each child-order convention, the smallest missing size lies on two computable adjacent integers with probability tending to one. The probability split between those integers also has a computable approximation with vanishing error. The source paper established the leading size. [Aldous and Janson](https://arxiv.org/html/2303.02529v3#S4.SS6) · [Brandenberger, Chin and Mossel](https://arxiv.org/abs/2609.24973)

| Child order | What determines the transition | Proof and replay |
| --- | --- | --- |
| Retained | The missing patterns at the transition are orientations of the caterpillar. Their count has a Poisson limit, yielding an elementary formula for both probabilities. | [Ordered theorem and exact checks](./proof.md) |
| Forgotten | A product over the unordered shape probabilities gives the coverage probability. Successive median coverage times separate by at least a harmonic factor. | [Unordered theorem, error order and exact checks](./unordered.md) |

The full distribution has a more accurate approximation. Its tail at each size is the probability of covering that size in a Poisson sample of shapes. Taking successive differences gives every atom. The total variation error is at most $n^{-1+o(1)}$ for either child-order convention. [Full distribution, proof and calculator](./all-sizes.md)

Using the actual mean and variance of each clade count improves the full-distribution rate to $n^{-3/2+o(1)}$. A correction using any fixed number $R$ of moments gives error at most $n^{-(R+1)/2+o(1)}$. At 1,000 leaves the mean-and-variance errors are about 0.000167 for ordered shapes and 0.000126 for unordered shapes. The finite checks include cases where the third-order correction worsens the estimate. [Moment corrections, proof and finite comparisons](./moment-correction.md)

At 1,000 leaves the ordered two-point forecast has total variation error between 0.009006891 and 0.009006892. The unordered two-point forecast at the same size has error between 0.361952398 and 0.361952399. For the full distributions the corresponding errors are about 0.008251 and 0.002770. Two finite-tree recurrences also certify the errors at 256 and 512 leaves. [Two-point results](./finite.md) · [Full-distribution certificates](./all-sizes-results.json)

The asymptotic results have written proofs. Lean checks finite combinatorial statements, and the standard-library Python programs independently check the reported numerical enclosures.

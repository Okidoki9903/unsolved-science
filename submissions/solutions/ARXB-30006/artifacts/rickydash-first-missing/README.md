# Smallest missing clade in a critical beta-splitting tree

Which branching pattern is the first to be absent when patterns are inspected in order of leaf count? For each child-order convention, the smallest missing size lies on two computable adjacent integers with probability tending to one. The probability split between those integers also has a computable approximation with vanishing error. The source paper established the leading size. [Aldous and Janson](https://arxiv.org/html/2303.02529v3#S4.SS6) · [Brandenberger, Chin and Mossel](https://arxiv.org/abs/2609.24973)

| Child order | What determines the transition | Proof and replay |
| --- | --- | --- |
| Retained | The missing patterns at the transition are orientations of the caterpillar. Their count has a Poisson limit, yielding an elementary formula for both probabilities. | [Ordered theorem and exact checks](./proof.md) |
| Forgotten | A product over the unordered shape probabilities gives the coverage probability. Successive median coverage times separate by at least a harmonic factor. | [Unordered theorem, error order and exact checks](./unordered.md) |

The infinite-size results have written proofs. Lean checks finite combinatorial statements, and the standard-library Python programs independently test the finite laws. Neither convention has a certified numerical approximation error at a specific large tree size.

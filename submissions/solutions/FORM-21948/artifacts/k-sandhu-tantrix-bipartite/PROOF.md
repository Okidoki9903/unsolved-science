# The Tantrix graph is bipartite for every number of colors

Burgiel and El-Hashash ask in Section 5, Question 5, whether a chosen Tantrix graph is bipartite. Section 3 treats the three-color example built from 14 commercial tiles. Here we prove bipartiteness for the arbitrary-size family described by taking all eligible pairings in Section 4. [Source paper, Sections 3–5](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/9E815C4E6F6D653A8013862D1EE4E268/S0025557217000080a.pdf/open_questions_on_tantrix_graphs.pdf#page=5)

## Statement

Fix \(n\) named colors and consider circular words containing each color twice. The vertices are classes of words under cyclic rotation. Distinct vertices are adjacent when representatives differ by swapping two neighboring entries around the circle. All \(2n\)-sided tiles are included, with reflections treated as distinct unless related by a rotation. The resulting simple graph is bipartite for every \(n\). Restricting its vertex set to any selection of tiles preserves the same coloring.

## Proof

Order the colors \(1<2<\cdots<n\). For a linear representative \(w\), let \(I(w)\) count pairs of positions \(i<j\) with \(w_i>w_j\). Assign the vertex the parity of \(I(w)\).

Moving an initial color \(a\) to the end changes only the inversion contributions involving that particular occurrence. Before the move it contributes the number of later entries smaller than \(a\). After the move it contributes the number of earlier entries larger than \(a\). The sum of these two counts is \(2n-2\), since the other occurrence of \(a\) contributes to neither count. Hence the counts have the same parity, and the color is invariant under a one-position rotation. Iteration covers every rotation.

Swapping adjacent distinct entries within a linear representative changes exactly the inversion of that pair. Every third entry lies on the same side of both swapped positions, so its combined contribution with them is unchanged. For a swap across the first/last boundary, rotate both representatives one position left. The two swapped entries are then adjacent at the end of each representative, and rotation keeps both colors unchanged. Thus every edge joins vertices of opposite parity, as required.

For \(n=2\), the word \(1122\) has even inversion count, while \(1212\) has odd inversion count. Swapping the middle pair joins their rotation classes. For \(n=0,1\) the graph has one vertex and no edges.

## Lean formalization

[Solution.lean](./Solution.lean) defines the vertex type using Mathlib's list-rotation setoid relation and defines the edges through adjacent exchanges of representatives. The theorem `Tantrix.adj_of_boundary_swap` verifies the wraparound case explicitly. The final theorem `Tantrix.tantrixGraph_isBipartite` constructs a proper coloring by `Fin 2` for every \(n\).

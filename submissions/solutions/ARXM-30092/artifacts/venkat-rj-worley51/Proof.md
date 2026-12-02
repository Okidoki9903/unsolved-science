# When does a finite-difference lattice of ideals have finite covers?

This answers Problem 51 of Dale R. Worley’s November 9, 2026 working notebook. The corresponding catalog entry, ARXM-30092, links the April arXiv version, which stops at Problem 50. The representation paper also poses the finite-cover question in Section 8. [Problem 51 in the author’s notebook](https://theworld.com/~worley/Math/problem-notebook.pdf#nameddest=problem-51) · [Representation paper](https://arxiv.org/abs/2603.05841v3) · [Catalog](https://unsolvedscience.org/problems/#ARXM-30092)

## The criterion

Let \(P\) be any poset and \(R\) a lower order ideal. Write \(L_R\) for the ideals whose symmetric difference with \(R\) is finite, ordered by inclusion. Split \(P\) at \(R\). For a point outside \(R\), count its strict predecessors outside \(R\). For a point inside \(R\), count its strict successors inside \(R\). Either count may be infinite.

**Theorem.** Every member of \(L_R\) has finitely many upper and lower covers if and only if, for every nonnegative integer \(n\), both sets below are finite.

\[
\begin{aligned}
 A_n &= \{x\notin R: |\{y\notin R:y<x\}|\le n\},\\
 B_n &= \{x\in R: |\{y\in R:x<y\}|\le n\}.
\end{aligned}
\]

The test uses only the given order and the chosen ideal. It applies to infinite posets, including posets with elements that can never change membership in a finite modification.

## Proof by distance from the reference ideal

Two ideals in this component form a cover precisely when they differ by one element and are comparable. To see this, take \(I\subsetneq J\). The difference is finite. Adding a minimal element of \(J\setminus I\) to \(I\) gives an intermediate ideal unless the difference has size one.

The distance between \(I,J\in L_R\) in the undirected cover graph is \(|I\mathbin{\triangle}J|\). Each step changes one element. A path of this length first removes maximal elements of \(I\setminus J\) and then adds minimal elements of \(J\setminus I\). Choosing extremal elements of the finite differences suffices because both endpoints are lower sets.

Consider the ball of radius \(n+1\) about \(R\). The union of its membership changes outside \(R\) is exactly \(A_n\). To add \(x\notin R\), every exterior strict predecessor and \(x\) itself must enter. Adding precisely those elements produces the ideal \(R\cup{\downarrow}x\) and attains this minimum. Dually, the union of its membership changes inside \(R\) is \(B_n\), attained for each eligible \(x\) by the ideal \(R\setminus{\uparrow}x\).

If every vertex has finite degree, each ball of finite radius is finite by induction on the radius. Its members differ from \(R\) on finitely many points. Their union of changes is therefore finite, proving necessity.

Conversely, suppose every \(A_n,B_n\) is finite. Each ideal in the radius-\(n+1\) ball is determined by its subset of changed points in the finite set \(A_n\cup B_n\). The ball is therefore finite. Every vertex lies at a finite distance \(d\) from \(R\), and all its neighbors lie in the ball of radius \(d+1\). This proves sufficiency.

## Independent formal proof

The accompanying Lean proof establishes the same criterion by a different argument. For each outside point, take its set of exterior strict predecessors. For every fixed finite set \(F\), consider the points having *exactly* \(F\) as this set. If such points exist, \(R\cup F\) is an ideal in the component and each of those points is immediately addable there. Hence finite upper branching forces each such family to be finite.

Conversely, at an ideal \(J\) in the component, an addable exterior point has its exterior predecessors among the finite set \(J\setminus R\). There are only finitely many subsets of that set. Each is the predecessor set of finitely many exterior points by hypothesis. Other addable points belong to the finite set \(R\setminus J\). Taking the complementary ideal in the opposite order gives the lower-cover statement.

To pass from exact predecessor sets to the numerical test, use induction on \(n\). The set \(A_0\) is the family with empty predecessor set. Every exterior predecessor of a member of \(A_{n+1}\) belongs to \(A_n\), since its predecessor set omits at least itself. There are finitely many possible predecessor sets once \(A_n\) is finite. Conversely, points with any one finite predecessor set of size \(n\) all belong to \(A_n\). The same argument applies on the inside after reversing the order. The formal theorem is `Worley51.finite_covers_iff_bounded_layers`. [Lean proof](FiniteCovers.lean)

## Examples

- In the integer chain with \(R=\{k:k\le0\}\), each test set has \(n+1\) elements. The component is a chain with one neighbor in each direction at every vertex.
- Take one bottom element and infinitely many incomparable elements above it, with \(R\) empty. The empty ideal has just one upper cover. Every point above the bottom has one strict predecessor, so \(A_1\) is infinite. Adding the bottom exposes infinitely many choices. Inspecting the reference ideal alone misses the obstruction.
- With \(P=\mathbb Q\) in its usual order and \(R\) empty, each point has infinitely many predecessors. All the test sets are empty and the component consists only of the empty ideal. This explains why infinite predecessor sets must be excluded from each bounded layer.

Worley’s representation supplies the finite-difference model and its connected-component interpretation. The claim here is the two-sided criterion in that model. His earlier Remark 2.13 also explains why merely inspecting the number of covers of each underlying point gives a different test. [Representation theorem](https://arxiv.org/abs/2603.05841v3) · [Remark 2.13](https://arxiv.org/abs/2511.07611)

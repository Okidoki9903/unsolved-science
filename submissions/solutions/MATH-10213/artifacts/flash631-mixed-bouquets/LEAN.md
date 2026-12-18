# Lean proof of the heterogeneous graceful construction

Build [Heterogeneous.lean](Heterogeneous.lean) with Lean 4.36.0.

```text
lean -j 1 -DwarningAsError=true Heterogeneous.lean
```

The proof uses Lean's standard library. [lean-proof.txt](lean-proof.txt) records the version and axiom report.

## Inputs

- A rooted graceful graph contains its vertex labels and one edge for each index in `Fin q`. Edge `e` is oriented from the smaller label to the larger one and has difference `e+1`. The root has label `q`.
- Each layer supplies its own seed with `q` edges, a coloring of the nonroot vertices with at most three colors, a type of columns, and a digit set. Its zero row represents the shared root. Every difference of two distinct rows is a bijection from the columns onto the digit set. Taking differences with the zero row gives the required permutations of each nonzero row.
- The layers form a disjoint partition of the integers from `−r` to `r`. `Layer.neg_mem` proves that the row hypotheses imply symmetry of each digit set. `singletonLayer` gives the layer with support `{0}` for any colored seed.
- The cap is a rooted graceful graph with `r` edges and maximum label at its root.

## Guarantees

`Vertex` keeps cap vertices and the nonroot vertices of each copy, tagged by layer and column. `copyVertexOf` sends each seed root to the same cap root. `Edge` and `endpoints` describe the edges of the cap and all copies after gluing. `noLoops` and `noParallelEdges` show these edges form a simple graph.

`copy_vertex_band` and `copy_edge_band` prove exact local results for each layer. Vertex injectivity handles repeated coarse labels across layers by using the disjoint digit sets, then handles repeated digits within one layer by using the row bijection. For edges, quotient and remainder locate the unique band for each difference above `r`, the digit partition locates its layer, and the row-difference bijection locates its copy. The cap supplies the lengths from `1` through `r`.

`graceful_amalgamation` gives the result with natural-number labels. The glued root has label `(2r+1)q+r`, vertex labels are distinct and bounded by that value, and every integer from `1` through `(2r+1)q+r` occurs exactly once as an absolute difference of the labels at an edge's endpoints.

This theorem starts with graceful seeds and cap, valid colorings, and the matrix and partition hypotheses. The application to triangular cacti uses their graph topology and specific matrix existence results as separate inputs. For finite matrices, `ExactEnumeration.ofFn` converts a list-permutation proof against a duplicate-free target list into the row premise.

## Strict labels and four-mark rulers

[HookedLift.lean](HookedLift.lean) proves vertex injectivity, exclusion of the forbidden vertex label, and exact edge-difference multiplicities for the strict construction. [RulerLayers.lean](RulerLayers.lean) proves the directed-pair identity for the twelve even permutations and checks the four input tables. Both files build independently using the same Lean command with the corresponding filename. [Hooked proof transcript](lean-hooked-proof.txt) · [Ruler proof transcript](lean-rulers-proof.txt)

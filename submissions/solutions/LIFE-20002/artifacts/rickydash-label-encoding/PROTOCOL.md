# Label storage invariance in the Open Problems scorer

This is a paired software experiment for LIFE-20002. The two inputs are the
official label-projection test solution and its distributed prediction. The
unit of comparison is a complete metric invocation on a fixed pair of files.

## Hypothesis and inputs

The task API declares the observed and predicted labels as strings. At task
revision `f37b6048a071ee81280b05e4b5c582903fa6287b`, both scoring components
access the pandas categorical dictionary before calculating the score. We
expect an otherwise equivalent H5AD string array to prevent scoring.

Use the two public resources under
`https://openproblems-data.s3.amazonaws.com/resources_test/task_label_projection/cxg_immune_cell_atlas/`.

| Input | SHA-256 |
|---|---|
| solution.h5ad | `845a7d3e7511689e432fe328f5abeee2f3550517fe0650209f1450186e39ae43` |
| prediction.h5ad | `755102926edfce408db714750ba79e133fa4a4c448a22b9956ac3c1b18adf88d` |

## Comparisons fixed before scoring

1. Run the unchanged accuracy and F1 components on the original pair.
2. Cross both storage formats independently for the solution and the prediction
   to give four pairs. Check the on-disk encoding and read back the ordered
   cell identifiers and labels. Every pair must contain the same cells, human
   annotations and predictions in the same order as the public inputs.
3. Run both components on all four pairs before and after a minimal repair.
   Record each status and, when produced, all four official scores. Check scores
   against a separate confusion-count calculation on the observed union of
   true and predicted classes, with an absolute tolerance of 1e-12. Retain
   the official metric IDs and output provenance. A repair must also retain
   the scores on originally working inputs.
4. Add component regressions for an ordinary writer's all-distinct string
   column, differing class vocabularies, unused category levels and row-order
   rejection. Check missing categorical labels continue to fail on both sides.
   Document the behavior observed in each environment.

Only the storage representation changes in the real-resource comparison. There
is no model fitting, tuning, cell selection, new split or parameter search.
There is no hypothesis here about a leaderboard method's accuracy or why any
published leaderboard result is missing.

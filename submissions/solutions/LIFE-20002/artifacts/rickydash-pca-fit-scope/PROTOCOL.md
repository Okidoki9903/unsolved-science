# Predeclared sensitivity of label projection to where PCA is fitted

**Question.** With the same normalized expression, features, classifier and
batch split, how much do label predictions change if the unsupervised PCA fit
includes the query expression? The official benchmark permits its supplied
representation.

Use the official `cxg_immune_cell_atlas` test resource (600 cells, 1,500 features;
SHA-256 `ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c`).
Evaluate **every** one-batch holdout (A29, A31 and A35) once, using task
`f37b6048a071ee81280b05e4b5c582903fa6287b` to construct the official train,
unlabelled query and solution files. Choose each split's smallest positive
integer seed that selects that batch in Python's categorical sampling order.
Verify the resulting memberships against the original cell IDs. Each seed
selects an existing batch.

| Representation | PCA fit | Purpose |
|---|---|---|
| Supplied | Copy the distributed 50-dimensional coordinates | Anchor to the task as shipped |
| All cells | Fit on normalized expression from all 600 cells | Matched comparison that uses unlabelled query expression |
| Training cells | Fit on normalized expression from just the two reference batches | Matched comparison that can project an incoming query |

For both recomputed representations, take **all 1,500 supplied features in
file order** and use float64, mean-centered PCA, 50 components, full deterministic
SVD, no whitening or additional scaling. Transform training and query cells
with the fitted model. Perturb only held-out expression and verify that the
training-only PCA center and training coordinates are unchanged. The supplied
normalization and feature panel are fixed for all arms. Their original
selection and the provenance of the supplied PCA are outside the paired
comparison.

Run unchanged Logistic Regression and KNN with task defaults. Predictions
receive only the two official method inputs. Record all predictions before
opening the solution files for scoring. Keep every cell, including labels
absent from its reference. Use the task's accuracy and macro, micro and
weighted F1 components. Independently check the scores from counts. Report
batch sizes, class support, missing reference labels, convergence warnings
and method resource use.

**Primary summaries.** For each batch and each method, report training-only
minus all-cells accuracy and macro F1, plus the number of query cells whose
predicted label changes. Report the unweighted mean of the three paired
differences for each method. Include the supplied arm as a descriptive anchor.
The three batches from one prepared dataset support descriptive comparisons.

The earlier split-audit draft reported supplied-embedding scores on A29 and A31.
Those anchor scores were known before this protocol. The PCA-fit comparisons
and the A35 anchor had not been evaluated in this project at registration.

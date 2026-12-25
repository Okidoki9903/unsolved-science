# Independent dataset replication on pancreatic islet cell labels

This extension is registered after the immune-atlas results. Apply the
same two-method, three-representation analysis to the Open Problems Mouse
Pancreatic Islet Atlas test resource. It is the other publicly listed
`cxg_` dataset under the official common test-resource prefix. Eligibility
was checked using its metadata and dimensions. No mouse predictions or
scores were inspected before this registration.

The input is
`https://openproblems-data.s3.amazonaws.com/resources_test/common/cxg_mouse_pancreas_atlas/dataset.h5ad`,
SHA-256 `a7d5b80c9c6c523935266a88eb0ade94a78cf0e4749f77edeb4fdc4883fb3c0e`.
It contains 600 cells, 1,500 fixed features, normalized expression and 50
supplied PCs. Each observed batch has the prefix
`mouse_pancreatic_islet_atlas_Hrovatin__Fltp_2y__`.

| Held-out batch suffix | Cells |
|---|---:|
| MUC13974 | 266 |
| MUC13975 | 123 |
| MUC13976 | 211 |

Use all three in the table order. The task revision, positive-seed selection,
method defaults, original-versus-recomputed arms, PCA settings, perturbation
control, identity checks, metric order, scoring embargo, class support
report and convergence-warning handling are those of the frozen immune study.
Compare training-only minus all-cell PCA for each method within each dataset.
Report the six mouse fold-by-method accuracy and macro-F1 differences, the
number of changed labels in each pair, and the two equal-batch means per
method. Independently recompute every prediction and score.

Compare signs and magnitudes with the human immune results descriptively.
Show both resources separately. A reversed, zero or mixed effect is equally
reportable. The study does not train a cross-species classifier. Each dataset
supplies its own reference, held-out batches, labels and fixed input panel.

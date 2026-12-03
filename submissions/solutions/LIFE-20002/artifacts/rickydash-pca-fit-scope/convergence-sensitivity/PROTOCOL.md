# Predeclared Logistic Regression convergence sensitivity

This comparison is registered on exact catalog parent
`11467e785285b64b485cb656484eebc86408429f`, after the PCA component-count
sensitivity and before computing or inspecting any higher-iteration prediction
or score described below.

Known at registration: all default `LogisticRegression()` predictions and
scores across 10, 20, 30, 40 and 50 components, including 70 convergence
warnings among 120 fitted arms. No `max_iter=5000` classifier has been run or
inspected for this comparison.

## Fixed inputs and comparison

- Human immune atlas SHA-256:
  `ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c`
- Mouse pancreatic-islet atlas SHA-256:
  `a7d5b80c9c6c523935266a88eb0ade94a78cf0e4749f77edeb4fdc4883fb3c0e`
- Task source: `openproblems-bio/task_label_projection` at
  `f37b6048a071ee81280b05e4b5c582903fa6287b`
- Existing frozen component-count evidence: catalog parent above.

Use the same two feature panels, five component counts, three held-out batches
per resource and two PCA fitting populations. Reconstruct every representation
exactly as registered previously and require every regenerated default
Logistic Regression prediction to match the frozen component-count evidence.

Compare:

- official/default `LogisticRegression()` (`max_iter=100`); and
- sensitivity `LogisticRegression(max_iter=5000)`.

All other constructor defaults—including solver, tolerance, penalty, C,
intercept and class handling—must remain unchanged. Use one BLAS thread and do
not tune any parameter after seeing outcomes. Call the sensitivity
"higher-iteration" rather than "converged" unless all 120 fits emit no
`ConvergenceWarning`.

Fit classifiers using reference labels only. Finish and preserve every default
and higher-iteration prediction before opening held-out truth for scoring.

## Registered outcomes

For each dataset, panel, component count, fold and PCA fitting population,
report whether a warning occurs and how many query predictions change between
default and higher-iteration fits.

For both iteration budgets, report training-only minus all-cells:

- accuracy;
- official macro-F1; and
- pairwise-fixed macro-F1 using one truth/prediction universe within that
  iteration-budget comparison.

Give the three batches equal weight within each prepared resource. For each of
the 20 dataset-by-panel-by-component combinations and for mean accuracy and
fixed-class macro-F1, compare the higher-iteration sign with the frozen default
sign. Report all 40 sign comparisons, the number retained, and each exception.
Also report mean magnitude changes and the total cell-level changes separately
for default arms that did and did not warn.

The default scores remain the benchmark outputs even if the sensitivity
differs. Do not replace them, select a dimension, or claim that warning absence
proves an exact optimizer solution. Make no population-level inference from
three batches.

## Verification and limits

- Preserve 48,000 predictions (24,000 per iteration budget), warnings, scores,
  commands, software versions and exact source hashes.
- Mutation-test both iteration budgets, component grid, source/HVG/cell
  identity, frozen-default anchor, complete new predictions and byte checks.
- Have an independent reviewer reconstruct every fit without importing the
  implementation and verify predictions, warnings, scores and sign decisions.
- Treat results as solver-budget robustness for six prepared holdouts only;
  they do not establish biological generality or recommend changing task
  defaults.

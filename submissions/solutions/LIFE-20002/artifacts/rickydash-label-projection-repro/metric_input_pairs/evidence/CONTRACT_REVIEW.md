# Independent contract review: metric input pairs

Separate AI reviewer; 2026-12-02. Pre-execution review, not human peer review.
Task source: `f37b6048a071ee81280b05e4b5c582903fa6287b`.

## Rationale

The prediction and solution file APIs require `dataset_id` and `normalization_id`
string fields. Official method and control implementations inspected here copy
both identifiers from method-facing test input. The benchmark workflow passes a
state's method output to the metrics with that same state's solution. Equality
checks therefore defend attribution of a score to the intended prepared dataset.
They do not prohibit a method from performing its own internal preprocessing.

Both current metrics emit output identifiers from the solution while ignoring
the corresponding prediction identifiers. A metadata-only mismatch can therefore
be concealed in an otherwise numerically plausible score. Testing this while
holding labels fixed is an appropriate software integrity check; it does not
constitute evidence of changed biological performance.

An empty prediction/solution pair is not a usable accuracy evaluation. The exact
old F1 outputs must be reported separately: macro F1 may be NaN while micro or
weighted F1 may be zero. Do not generalize a NaN finding to every metric without
checking the actual raw outputs.

## Compatibility nuance requiring explicit documentation

Current metrics require ordered equality of the two observation-name indices.
That already rejects ordinary reordered or different cell IDs. Equal duplicate
indices cannot distinguish a permutation within one duplicated name. Requiring
unique, nonempty indices is a reasonable tightening for unambiguous cell pairing,
but the current file API does not explicitly require uniqueness and AnnData can
store duplicate indices. Describe this as an explicit added precondition, not
as an existing schema clause or a proof that every old duplicate-ID score is
numerically wrong. Retain a uniquely named row-order rejection control.

Expose the new pairing preconditions in component/API documentation. Preserve
the existing observed label-vocabulary rules, label-encoding behavior, formulae,
method metadata and valid input scores. The label-storage repair in PR #42 and
PCA/macro-F1 interpretation work remain separate contributions.

## Sources inspected

- `src/api/file_prediction.yaml`, `file_solution.yaml`, `file_test.yaml`,
  `file_score.yaml`, and `comp_metric.yaml`.
- Both metric implementations and configurations.
- `src/workflows/run_benchmark/main.nf`, especially method input/output state
  pairing and normalization-based routing.
- Method and control output metadata assignments, including methods that use
  counts or perform model-specific preprocessing internally.
- The task PR template and applicable metric-config contribution instructions.

No metric runtime or candidate test was executed by this reviewer at this stage.

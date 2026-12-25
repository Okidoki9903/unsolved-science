## Why this change

The processor currently copies actual missing source annotations into training
labels and query truth. Downstream behavior is inconsistent: KNN/LR stringify
training labels, whereas frequency controls omit missing values. A native
12-cell reproduction retains five null training labels, then default KNN emits
the literal prediction `nan` while majority/random controls use only A. This
can make benchmark methods operate on different effective label vocabularies.

## Change

- Validate the configured `--obs_label` immediately after reading the source.
- Raise `ValueError` if that column is absent or contains any actual missing
  value, before constructing or writing splits.
- Preserve literal labels, including `nan`, `None`, empty strings and whitespace;
  honor a custom column and ignore missing values in unused annotations.
- Register focused CLI regression coverage and document the argument/changelog.

There is no row filtering, imputation, label coercion or split change. This is a
source-input guard for the existing supervised task. Metric-input validation
in #42 is complementary: it cannot protect training annotations before fitting.

## Executed validation

Two fresh-source/download campaigns used Viash 0.9.7 native executables and the
same pinned Python 3.12.16 environment. Each completed 38 component commands
plus 11 setup commands, with every exit code expected.

- Existing processor test and all eight new CLI cases pass, covering nulls in
  both partitions, actual null versus literal text, custom/absent annotation,
  categorical values/order, numeric fields and preserved output sentinels.
- Attaching the regression to original production code passes the valid case,
  then fails specifically because missing training labels were accepted.
- The official 600-cell immune test resource gives identical ordered splits,
  predictions and score files before/after repair. A label-column alias gives
  the same split bytes. Deliberately inserted training/query nulls are rejected
  before outputs; those invalid official copies are never fitted or scored.
- Existing LR and KNN tests pass. Their raw metrics are unchanged:

| Method | Accuracy / micro F1 | Macro F1 | Weighted F1 |
|---|---:|---:|---:|
| Logistic Regression | 0.47265625 | 0.3282285418 | 0.4486729881 |
| KNN | 0.38671875 | 0.2113425145 | 0.3211704881 |

Separate AI review found no material patch issue and independently reproduced
all 16 raw metric values per campaign from confusion counts. It checked 110
stable artifacts across the two runs, including pinned sources and raw outputs.
The archived evidence records a wording-only correction to a derived report
flag; raw H5ADs, scores and logs did not change.

Reproduce the registered tests with the normal project test command:

```bash
viash test src/data_processors/process_dataset/config.vsh.yaml
```

Local validation used `-c '.engines := []' --runner executable` with explicitly
pinned dependencies and core source. Docker, Nextflow and hosted CI are separate
and were not executed as part of these local campaigns.

## Evidence and scope

The complete reproducibility bundle accompanies the existing LIFE-20002
[catalog draft #3416](https://github.com/Okidoki9903/unsolved-science/pull/3416)
under `artifacts/rickydash-label-projection-repro/input_labels`. Its fixed
[protocol was published before native execution](https://github.com/RickyDash/unsolved-science/commit/1d8bf5bed22d008d89546780f3d2c63a53eec5fc).

This does not show that a published benchmark contains missing labels: the
unmodified small resource has none. It establishes an input-contract failure
and valid-input compatibility, not biological generalization or improved model
accuracy. Files supplied directly to methods without this processor remain
outside the guard. Empty-string policy is intentionally left separate.

This contribution builds on and credits the existing Open Problems task and
authors. Submitted as a draft for maintainer review.

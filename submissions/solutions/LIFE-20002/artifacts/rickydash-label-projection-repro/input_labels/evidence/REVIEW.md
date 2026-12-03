# Independent review: complete source labels

## Review status: completed

On 3 December 2026, the independent verifier completed successfully against
both fresh campaigns and their repeat comparison. It returned exit code zero.
There are no unresolved material scientific or implementation findings from
this review. One report-field wording issue was found and corrected explicitly;
the executed runner and original reports are preserved, as detailed below.

Executed during verifier development: syntax parsing; a hand-calculated
four-cell confusion example with a prediction-only class (accuracy 0.5,
macro F1 1/3, micro F1 0.5, weighted F1 0.5); and the split/numeric-payload
checker against the completed prior native discovery. These checks passed in
the restored pinned Python environment. They are not substitutes for complete
campaign verification.

### Executed verification receipt

The command actually run used the restored Python environment:

```sh
PYTHONDONTWRITEBYTECODE=1 /workspace/scratch/04ec67b05786/life20002-env-20261203/bin/python \
  /workspace/scratch/04ec67b05786/catalog_continue_20261203/submissions/solutions/LIFE-20002/artifacts/rickydash-label-projection-repro/input_labels/verify_campaign.py \
  --work-dir /workspace/scratch/04ec67b05786/input-labels-campaign1-20261203 \
  --compare /workspace/scratch/04ec67b05786/input-labels-campaign2-20261203 \
  --output /workspace/scratch/04ec67b05786/input-labels-campaign1-20261203/results/independent_verification.json
```

Verifier SHA256:
`00378c040b09a3664d1a51372164fd2d3e25eb2caec9fd3192f14154548219ad`.
The JSON receipt contains `verified: true` and a successful comparison of
**110 stable artifacts**. Both campaigns were independently checked, rather
than accepting their completion flags. Each recorded 38 component commands
and 11 setup commands, with all exit statuses expected. The four intentional
nonzero exits were candidate rejection of the synthetic null input, candidate
rejection of the two null-mutated official copies, and the new regression
applied to the unchanged original processor. The latter failed at
`training_null: processor accepted invalid labels`, as intended. All eight
registered regression cases were present in the successful candidate test log.

For each campaign the verifier reconstructed all 16 raw metric values from
confusion counts. Original and candidate values were identical, with comparison
to the independent calculations within `1e-12` floating-point tolerance:

| Method | Accuracy | Macro F1 | Micro F1 | Weighted F1 |
|---|---:|---:|---:|---:|
| Logistic Regression | 0.47265625 | 0.3282285417758491 | 0.47265625 | 0.44867298807667827 |
| KNN | 0.38671875 | 0.21134251452066 | 0.38671875 | 0.3211704880993108 |

All 600 official-resource cells remained in the ordered 344/256 partition with
A29 held out. The query progenitor cell absent from training was retained.
Canonical and custom-label-alias split files were byte-identical across the
original and candidate; the prediction and score H5ADs were also identical.
Source measurements, feature order, supplied PCA and batch membership were
independently checked against the input. The two deliberately invalid official
copies were not supplied to recorded model or scoring commands.

Both newly generated synthetic campaigns reproduced KNN predictions
`['nan', 'A']`, majority predictions `['A', 'A']`, and random-control predictions
`['A', 'A']`. Five actual training-label nulls survived the original processor;
the candidate rejected that source before producing split files. No synthetic
metrics were computed. These repeat runs are software reproducibility evidence,
not independent biological replicates.

### Resolved reporting finding and exact source provenance

The executed runner initially emitted `models_fit_on_invalid_inputs: false` in
its compatibility report. That name was too broad: the synthetic discovery
deliberately fits KNN to an invalid source. The intended statement concerned
only the null-mutated **official-resource copies**. The final runner/report use
`models_fit_on_invalid_official_copies: false`.

Both campaigns executed the archived `report_correction/executed_reproduce.py`,
SHA256 `42d46c3e5dfa76577de830c6e6f0a3e1f92dd8312964b2aa5a96b1160b9db02b`.
The final runner has SHA256
`6be6fead6d140757ffa4a2ab793fa3f649f4f2c3a22769e4bac5796b486caa6f`.
The reviewer independently compared their complete text and verified that the
single key replacement produces the final file exactly. The recorded
`environment.json` runner hashes in both campaigns match the executed copy.
The final runner bytes were not used for those completed native executions.

The before/after compatibility reports were also independently compared as
JSON objects; they differ only by that key, with its false value preserved.
Both original reports have SHA256
`fffdc82a73f30256fe461ce6479082ed86f9f11163e0141d98cf33d729b28de4`, and both
corrected reports have SHA256
`a2d042cb75af63ca0139e29aa16244e8ad77baa4fe481c571019a7a0af2fbbf8`.
These match `report_correction/correction.json`. Raw prediction/score hashes
retained in the original reports still match the current H5AD files. This was
a derived-report wording correction, not a protocol, model, score or split
change, and it did not require further model execution.

## Scientific and source assessment

The processor at task revision `f37b6048a071ee81280b05e4b5c582903fa6287b`
copies the configured source annotation into training and solution labels. Its
file specifications require a string column, while the pinned generic core
validator checks required slot presence rather than null values. KNN and
Logistic Regression convert training labels to strings; majority and random
controls use frequencies that omit actual nulls. Therefore the annotation
contract can be interpreted inconsistently downstream.

The bounded repair is to check the entire selected `--obs_label` column before
constructing or writing any split. A null in query-bound rows is also invalid
for supervised evaluation. This preparation-time completeness check does not
permit query labels to influence model fitting. The selected column is the
authority: nulls in unused annotation columns must remain harmless. Actual
nulls must be distinguished from valid literal strings such as `nan`; blank
strings, ontology rules and global observation-ID validation are separate
questions. The reviewed candidate adds only explicit missing-column and
`isna()` rejection, plus registered regression coverage and configuration text.

The independent live reviewer confirmed a full native synthetic discovery with
the original processor, H5AD serialization, KNN and controls. This reviewer then
checked the two campaigns' newly generated synthetic artifacts independently;
the earlier discovery summary was not substituted for campaign evidence.

The global-ID alternative has an external standards basis: the CELLxGENE schema
linked by the OpenProblems dataset documentation requires unique observation
identifiers. But repeated barcodes across samples do not by themselves prove
duplicate biological observations. That hypothesis is outside this repair.

## Independent verifier design

The verifier imports neither `reproduce.py` nor scikit-learn. It reconstructs
accuracy and macro/micro/weighted F1 from integer confusion counts. As in the
original F1 component, macro averaging uses the union of labels observed in
truth or prediction, and weighted averaging uses truth support. Unused
categorical entries are not added to the metric vocabulary.

Checks cover source and tool revisions/checksums; original versus candidate
source scope; complete ordered cell partitions; query/solution alignment;
feature order, expression, PCA and feature metadata; labels and batch identity;
absence of labels from query files; all observed class support and retained
unseen labels; exact original/candidate and alias output bytes; raw H5AD scores
and summary tables; and the declared synthetic label disagreement.

It inspects every recorded exit status, intended label-rejection messages,
absence of partial invalid split outputs, the intentionally failing new
regression applied to the original processor, and all eight registered
regression case markers. Recorded model arguments must contain only the
declared training/query inputs; invalid official-source copies must not reach
model or metric commands. A second-run option re-verifies both campaigns and
compares stable source/data/output hashes, excluding runtime observations.

These are source, file and recorded-command checks, not an operating-system
trace of arbitrary file access. The verifier does not independently rerun
native components, Docker or Nextflow. An independent AI review is not human
peer review, and software correctness on synthetic inputs plus compatibility
on a 600-cell resource is not evidence of biological generalization.

## Primary source anchors

- [Processor](https://github.com/openproblems-bio/task_label_projection/blob/f37b6048a071ee81280b05e4b5c582903fa6287b/src/data_processors/process_dataset/script.py)
- [Task label contract](https://github.com/openproblems-bio/task_label_projection/blob/f37b6048a071ee81280b05e4b5c582903fa6287b/src/api/file_train.yaml)
- [KNN training](https://github.com/openproblems-bio/task_label_projection/blob/f37b6048a071ee81280b05e4b5c582903fa6287b/src/methods/knn/script.py)
- [Random-control frequency calculation](https://github.com/openproblems-bio/task_label_projection/blob/f37b6048a071ee81280b05e4b5c582903fa6287b/src/control_methods/random_labels/script.py)
- [Original F1 definition](https://github.com/openproblems-bio/task_label_projection/blob/f37b6048a071ee81280b05e4b5c582903fa6287b/src/metrics/f1/script.py)
- [Pinned generic validator](https://github.com/openproblems-bio/core/blob/1a25802f0a764a3edc7ec17947ac24c6d5c2a12d/packages/python/openproblems/src/openproblems/project/component_tests/run_and_check_output.py)
- [OpenProblems common-format documentation](https://openproblems.bio/documentation/fundamentals/datasets/)
- [Linked CELLxGENE schema, observation identifiers](https://github.com/chanzuckerberg/single-cell-curation/blob/main/schema/4.0.0/schema.md#index-of-pandasdataframe)

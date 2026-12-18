# Identical label predictions can fail scoring after an H5AD encoding change

The Open Problems label-projection metric components failed to score a valid
KNN prediction when either of two string columns used an H5AD string array.
The failure occurs before the accuracy or F1 calculation. This bundle
reproduces the defect, supplies the upstream patch and tests a bounded scoring
requirement for LIFE-20002.

## Paired result

On the distributed immune-atlas fixture, KNN correctly labelled 81 of 163
cells. There were 25 observed truth classes, 21 predicted classes and 27 in
their union. The cell IDs and labels were identical across every paired file.

| Solution labels | Prediction labels | Original accuracy and F1 | Repaired accuracy and F1 |
|---|---|---|---|
| Categorical | Categorical | Both scored | Both scored |
| Categorical | String array | Both failed | Both scored |
| String array | Categorical | Both failed | Both scored |
| String array | String array | Both failed | Both scored |

Every successful invocation agreed with the confusion-count reference to
1e-12. Accuracy and micro F1 were 0.49693251533742333, macro F1 was
0.2699924218442737 and weighted F1 was 0.4857982848780395. The original and
repaired scorers also handled the two untouched official files. The distributed
`score.h5ad` corroborates the accuracy. The predeclared crossing independently
varied the HDF5 representation of each label column, including reversed
category dictionaries with an unused level. The runner checks the actual
on-disk encoding, cell order, label values, metric IDs and result provenance.

The fix fits the existing encoder on observed label values and explicitly
rejects missing observations. A supplementary check showed that the original
encoder could conflate a missing categorical value with a valid class spelled
`nan`. The regression checks both situations.

## Reproduction

On Linux with Python 3.12, Git, curl and Java, start from this directory.

```bash
python3.12 -m venv /tmp/encoding-venv
/tmp/encoding-venv/bin/pip install -r requirements.txt
/tmp/encoding-venv/bin/python reproduce.py /tmp/encoding-run
```

Choose a fresh output directory. The script fetches checksum-pinned official
inputs and Viash 0.9.7, checks out the recorded sources, applies the patch
and verifies the repaired Git tree. It builds and runs the original and
repaired components with the native executable runner. The component metadata
checks require network access to their referenced DOI. Container execution
and hosted CI are separate acceptance steps.

| Evidence | Contents |
|---|---|
| `PROTOCOL.md` | Comparisons fixed before scoring at commit `c97f2c113a20f3dcc887b2eae57fb1a83c9988fe` |
| `results.json`, `reference.json` | All 20 paired command outcomes and the confusion counts used for independent scoring |
| `commands.json`, `raw-evidence.tar.gz` | Command statuses, time, peak RSS, 26 command logs and 14 raw score H5ADs from the clean run |
| `independent-review.md` | Separate AI review of source, regression coverage, independent count calculations and a fresh run |
| `upstream.patch`, `repro.json` | Source-equivalent patch and machine-checkable file manifest |

Two primary-team executions and an independent execution agreed byte-for-byte
on all 14 score files, the results table and the confusion-count reference.
The cold-download rerun used a new environment installed from the pins.
An initial cold download returned HTTP 503; bounded retries were added before
the successful cold run. The six registered native test scripts passed in
each complete run. Timing values describe this machine.

## Scope and provenance

The measured effect is whether the scorer accepts equivalent H5AD inputs.
The comparison holds the biology and the classifier output fixed. Benchmark-wide causes of missing results and performance on new datasets
require separate evidence. See the [AnnData on-disk specification](https://anndata.scverse.org/en/stable/fileformat-prose.html)
and [Open Problems task](https://openproblems.bio/benchmarks/label_projection/).

The task scripts and test resources come from Open Problems in Single-Cell
Analysis. The task code is MIT-licensed. New bundle code is MIT-licensed.
The underlying data are the CELLxGENE immune atlas from Domínguez Conde et al.,
*Cross-tissue immune cell analysis reveals tissue-specific features in humans*
(Science, 2022). The public prepared inputs identify the immune-atlas subsample
and `log_cp10k`. Data attribution and reuse follow [the study](https://doi.org/10.1126/science.abl5197),
[the collection](https://cellxgene.cziscience.com/collections/62ef75e4-cbea-454e-a0ce-998ec40223d3)
and the [Census CC BY 4.0 policy](https://github.com/chanzuckerberg/cellxgene-census#reuse).
The 2025 [benchmark framework paper](https://doi.org/10.1038/s41587-025-02694-w)
provides the scientific context.

The focused [upstream draft](https://github.com/openproblems-bio/task_label_projection/pull/42)
uses candidate `e9c4d353b8d625bf6404a772ebfb0c39cbb5e093` on base
`f37b6048a071ee81280b05e4b5c582903fa6287b`. The [earlier seed audit](https://github.com/Okidoki9903/unsolved-science/pull/3416)
concerns batch membership. To resume, check PR #42 for maintainer feedback or
hosted tests and compare any candidate to the tree pinned by this runner.

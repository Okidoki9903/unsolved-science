# Observed-batch integrity in label-projection splits

This follow-up demonstrates and repairs a second split-correctness defect in
the existing Open Problems label-projection processor. An unused categorical
level can be sampled as a held-out batch with no cells; zero/all holdout counts
also produce empty partitions while the process exits successfully. The repair
selects observed groups and rejects invalid splits before writing output.

This is part of the existing LIFE-20002 specification audit in
[catalog PR #3416](https://github.com/Okidoki9903/unsolved-science/pull/3416).
It adds no new catalog submission or scientific solution claim. The seed-zero
repair in [task PR #41](https://github.com/openproblems-bio/task_label_projection/pull/41)
has its own patch and evidence in the parent directory. The focused repair is [task draft #43](https://github.com/openproblems-bio/task_label_projection/pull/43).
It applies independently to the task's current main revision.

## What was demonstrated

The task's [processor](https://github.com/openproblems-bio/task_label_projection/blob/f37b6048a071ee81280b05e4b5c582903fa6287b/src/data_processors/process_dataset/script.py)
samples `batch_info.dtype.categories`. Categories are permitted values, and
need not all occur in the cells. The count check accepts zero and the entire
category count. Neither condition guarantees a usable classification problem.
The task [description](https://github.com/openproblems-bio/task_label_projection/blob/f37b6048a071ee81280b05e4b5c582903fa6287b/_viash.yaml)
requires training on reference batches and projecting labels onto held-out cells.

We executed generated Viash 0.9.7 native CLIs on the official 600-cell immune
resource and controlled variants. Every original successful execution in the
table actually wrote all three H5AD outputs; these are not expression-only
simulations of the source code.

| Input and declared split | Original train / query | Repaired train / query | Consequence |
|---|---:|---:|---|
| Unmodified resource, seed 123, k=1 | 344 / 256 | 344 / 256 | Exact valid memberships retained |
| Unmodified resource, seed 9, k=1 | 419 / 181 | 419 / 181 | Exact valid memberships retained |
| Add one unused batch level, seed 9, k=1 | 600 / 0 | 419 / 181 | Repair matches the unmodified metadata |
| Store batches as plain strings, seed 123, k=1 | `AttributeError` | 344 / 256 | Declared string input becomes usable |
| Unmodified resource, k=0 | 600 / 0 | Rejects before outputs | No empty query split |
| Unmodified resource, k=3 | 0 / 600 | Rejects before outputs | No empty training split |
| Replace the first cell's batch with missing, seed 123, k=1 | 345 / 255 | Rejects before outputs | Unknown-group cell cannot silently move to training |

The unused-level and missing-value inputs are deliberately constructed
robustness cases. The unmodified official file has three observed categories
and does not itself contain these metadata defects. Seed 9 was chosen to make
the fourth, unused category selected under the old algorithm, before inspecting
classifier outcomes. It is a deterministic counterexample, not a frequency
estimate for failures on biological datasets.

## Focused repair and compatibility

`upstream.patch` changes four task files: the processor, argument help, changelog
and a registered regression. It:

- rejects missing values in the selected batch column;
- converts strings to categories and removes unused levels;
- preserves the existing category order when input is already categorical;
- requires `1 <= num_test_batches < n_observed_batches`;
- uses the existing selection algorithm, methods and output API.

Plain string inputs use **lexicographic** category order. For example,
`batch1, batch10, batch2` is that order. AnnData 0.11.4's ordinary string-to-category
writer uses natural sorting, so arbitrary representations cannot be assumed to
give identical seeded splits. A deliberately ordered categorical column retains
its existing order. Record category order along with the seed, as in the parent
audit. The official A29/A31/A35 resource has the same order under both rules.

The registered regression executes twelve separate CLI cases: five valid inputs
and seven invalid inputs. It checks exact ordered membership, complete disjoint
partitions, nonempty training/query, batch separation, query/solution alignment,
label removal and rejection before files are written. It covers unused levels,
nonalphabetical order, multiple test batches, numeric-suffix strings, a custom
batch column, negative/zero/all/oversized requests, and one/zero observed groups.

## Classifier compatibility, with official raw scores

The secondary comparison used the unchanged official Logistic Regression and
KNN components, their default parameters and supplied PCA on the seed-123 split.
No scaling, balancing, fitting-scope change, filtering, tuning or label mapping
was added. All four prediction runs finished before the audit opened truth for
scoring. Both versions produced the same ordered predictions and every official
metric value:

| Method | Accuracy | Macro F1 | Micro F1 | Weighted F1 | Repaired wall time | Repaired peak RSS |
|---|---:|---:|---:|---:|---:|---:|
| Logistic Regression | 0.47265625 | 0.3282285418 | 0.47265625 | 0.4486729881 | 1.336 s | 170,472 KiB |
| KNN | 0.38671875 | 0.2113425145 | 0.38671875 | 0.3211704881 | 1.470 s | 172,400 KiB |

See `results/metrics.csv` for full precision and timings of both versions.
The measurement is elapsed time and Linux `wait4` peak RSS for the child process;
it is not a formal speed benchmark or total aggregate memory measurement.
No classifier convergence warning occurred in this seed-123 comparison.
Previous seed-123 scores were already public in #3416; this compatibility check
does not claim a blinded performance result or an accuracy improvement.

All 256 query cells were retained, including the one `progenitor cell` with no
training example. The seed-9 partition has two `erythroid lineage cell` query
cells with no training example. Complete class counts, ordered cell IDs,
matrix hashes and input hashes are in `results/split_reports.json`. The report
checks counts, normalized expression and PCA against source rows, plus feature
metadata, without adding labels to the method-facing query files.

## Execution and evidence

The primary completed campaign executed **34 commands**, with 29 successful
commands and five expected nonzero exits: the new regression on old production
code, old plain-string processing, and three deliberately invalid repaired
splits. See `results/verification.json`, `results/commands.json`, and all logs.
The candidate's ordinary official-resource test and new regression both passed.

A second completed campaign cloned fresh task/core sources and downloaded the
input and Viash again, while reusing the same pinned Python environment. It
reached all 34 expected statuses and reproduced 21 files byte-for-byte: twelve
raw H5AD prediction/score files, four prediction CSVs and five split/provenance
records. All sixteen official metric values agree. Timings and environment
timestamps are expected to differ. See `fresh_results/` and
`evidence/fresh-reproduction.json`.

Raw predictions and official score H5AD files are retained, alongside CSV
prediction/truth pairs written after fitting, split reports, versions and
checksums. Input expression matrices and generated full split files remain in
the execution directory and are reproducible from the checked input and code.
They are excluded from Git.

The initial development attempt is disclosed in
`evidence/development-attempt.json` and `evidence/development-commands.json`.
It stopped after 26 expected command statuses and four predictions, before
scoring, because the audit incorrectly required identical batch storage dtypes.
The correction compares exact values and indices while allowing AnnData to
recode a string column as categorical on output. Source review also corrected
an inaccurate sorting comment and strengthened its numeric-suffix fixture.
These are recorded development changes, not hidden successful experiments.

Independent AI review rebuilt the expected memberships for all fourteen cases,
checked thirty full split H5AD files per campaign, and recalculated all sixteen
metric values from integer TP/FP/FN counts to within `2e-15`. Across campaigns,
the reviewer verified 46 prediction/score/CSV/full-split files byte-for-byte.
Fourteen additional native probes passed. A separate checkout combining this
repair with PR #41's seed guard and unchanged seed regression passed all three
registered scripts. This is execution compatibility; overlapping changelog/test
registration edits may still need an ordinary merge resolution. See
`evidence/FINAL_REVIEW.md`, `evidence/coexistence-tests.log`, and the independent
verification JSONs. This AI review does not replace external human review.
Docker and Nextflow were unavailable. Hosted container tests require the task
maintainers' usual approval; local native success is not a container CI claim.

## Reproduce

Prerequisites: Linux, Python 3.12, Git, curl and Java suitable for Viash 0.9.7.
From this directory in a checkout of the contribution:

```bash
REPRO_DIR=$(mktemp -d /tmp/life20002-batch.XXXXXX)
python3.12 -m venv "$REPRO_DIR/venv"
"$REPRO_DIR/venv/bin/python" -m pip install -r requirements.txt
"$REPRO_DIR/venv/bin/python" reproduce.py --work-dir "$REPRO_DIR/run"
"$REPRO_DIR/venv/bin/python" verify_campaign.py --work-dir "$REPRO_DIR/run" --input "$REPRO_DIR/run/dataset.h5ad" --output "$REPRO_DIR/independent-verification.json"
```

The runner refuses to overwrite an existing run directory. It clones exact
sources, applies the patch, checks consumed-source hashes, downloads and verifies
Viash and the small resource, builds actual components, runs regressions and
paired comparisons, and writes all results under `run/results/`. Standard task
container testing is separately available to equipped reviewers:

```bash
viash test src/data_processors/process_dataset/config.vsh.yaml
```

### Pinned identities

| Item | Revision or checksum |
|---|---|
| Task base | `f37b6048a071ee81280b05e4b5c582903fa6287b` |
| Published task repair | `229ab9a6776a88162cc7a96ea3fdc6f68ab1a13a` |
| Common submodule | `d2678f23bc1ac2ec0a87574b6622bbbc00828e6f` |
| Python core helper | `1a25802f0a764a3edc7ec17947ac24c6d5c2a12d` |
| Pre-execution protocol | `64cbd008de2396a915e584404b5fdec47b356273` |
| Viash 0.9.7 SHA-256 | `63f282fa1d49bc6a52fe2e25e265bce8b4223f0d8f521d38094942deb5a1ccc4` |
| Input SHA-256 | `ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c` |
| Patch SHA-256 | `0a1ecb8a9eb192b5e3fa84d513b092629d49c3f2c8e5a2469a2e2223ed27006b` |

The follow-up used Python 3.12.16 with all packages pinned in `requirements.txt`;
the original seed audit used Python 3.12.14. Environment records distinguish them.
The task patch tree is `952bc9a2d407c3f28ae5e97364849c343074bdde`.

## Scientific scope and credits

This is a software-validity and reproducibility repair. No model improvement,
leaderboard result, biological-generalization result or solution of LIFE-20002
is claimed. The task remains batch holdout. A batch label is not automatically
an independent donor or study, and no biological confidence interval is inferred
from the individual cells. Prepared PCA/HVG provenance remains that of the
official resource; this experiment makes no train-fitted preprocessing claim.

Credit to Open Problems and its task authors and contributors, including Nikolay
Markov, Scott Gigante, Robrecht Cannoodt and the authors listed in `_viash.yaml`.
See the framework paper [DOI 10.1038/s41587-025-02694-w](https://doi.org/10.1038/s41587-025-02694-w),
the original [Domínguez Conde et al. study](https://doi.org/10.1126/science.abl5197),
and CELLxGENE. The [official prepared resource](https://openproblems-data.s3.amazonaws.com/resources_test/common/cxg_immune_cell_atlas/dataset.h5ad)
is checked by exact bytes; it is a small subsample, not a full atlas. Dataset
CC BY 4.0 attribution and source evidence are in the parent
`evidence/provenance-and-license.json`; the code licenses are the parent's MIT
`LICENSE` and `LICENSE-OpenProblems.txt`. Do not conflate the data and code terms.

The existing merged catalog audit #484 is acknowledged in the parent submission.
This continuation also checked #3823 (metric encoding), #3825 (PCA fitting scope)
and task #32, #41 and #42; no duplicate observed-batch repair was found. The
follow-up stays in #3416 to keep related split-integrity evidence together.
Prepared by public handle RickyDash with GPT-6 Astra Pro assistance.

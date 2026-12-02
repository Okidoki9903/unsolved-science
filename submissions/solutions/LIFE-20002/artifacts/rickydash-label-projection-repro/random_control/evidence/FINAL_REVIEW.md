# Independent review: seeded random control and fixed-split chance audit

**Disposition: ready for focused upstream review.** Both completed campaigns
pass independent reconstruction, numerical verification and byte comparison.
No material source, compatibility, mathematical or evidence issue remains.
This is separate AI review, not hosted CI or human peer review.

Reviewed 2 December 2026. Source/protocol details, including the pre-campaign
CLI correction, are in `SOURCE_REVIEW.md`.

## Executed evidence

Local task candidate: `8e88c4a98cb1a982594bb30e2c32506abe60eade`; its tree
`7f9a8ab851b2e3c131137e746a4bdfabc3fe7e37` was published by the parent at
`461f02501f8f25c7430b9ceb1ebeef1539720428`.

Independent audits inspected the completed directories
`/workspace/scratch/04ec67b05786/random-control-run1` and
`/workspace/scratch/04ec67b05786/random-control-run2`.
Each has **134 component-related commands and eleven setup commands**, all with
the expected zero exit status. Its 38 scored prediction cases comprise two
unchanged classifiers, two fixed controls, 32 declared random seeds and two
additional repeats. The **76 original-metric calls produce 152 raw values**.
Intervention, controlled-original and unknown-option diagnostic predictions are
not added to the Monte Carlo sample.

The candidate passes all three registered native scripts. Unchanged random,
majority and true-label controls each pass both existing scripts. The candidate
regression contains six controlled-state and eight native CLI cases, including
zero, omission, maximum seed and invalid boundaries.

## Independent checks

`verify_campaign.py` imports neither task code, the runner nor sklearn metrics.
It checks source/input hashes and revisions; independently reconstructs the
seed-123 split; and checks expression/PCA/metadata fidelity, query-label absence,
and model arguments. All 256 query cells remain, including the single
`progenitor cell` absent from training.

All 32 seeded vectors are reconstructed from the pinned NumPy uniform stream
and training-weighted inverse CDF. All 152 raw scores are recomputed with exact
rational confusion counts and checked against H5AD values, identifiers,
provenance, JSON and CSV. Analytic accuracy moments and **all 256 scaled entries**
are independently checked.

Native repeats for seeds 0 and 31 have byte-identical predictions and scores.
The full original script, run by the disclosed direct-Python reference with
controlled ambient state for seeds 0/31, yields byte-identical predictions to
the candidate. This does not imply the old native CLI supported seeding.

The first independent audit passed; no scientific-verifier failure occurred.
The final byte list additionally includes the already-validated `outcomes.json`.
No experiment, candidate or numerical result changed during that coverage addition.

## Conditional chance results

The split has 344 training and 256 query cells, holding out batch category
`A29`. Chance follows training-label frequencies, not a uniform draw over types.

| Quantity | Independent result |
|---|---:|
| Analytic expected accuracy | `673/11008` = 0.06113735465116279 |
| Analytic variance of one draw's accuracy | `826077/3877634048` = 0.00021303634891128333 |
| Observed mean over 32 seeds | `471/8192` = 0.0574951171875 |
| Observed sample variance | `401/2097152` |
| Observed sample SD | 0.013827931893072555 |
| Observed minimum / maximum accuracy | 0.03515625 / 0.078125 |
| Mean minus analytic expectation | -0.003642237463662791 |

These describe conditional algorithmic randomness on fixed data. There is no
significance cutoff, excluded seed, biological confidence interval, or post-result
tuning. Two campaigns repeat the same **32 seeds, not 64 independent samples**.

| Random metric | Mean | Sample SD | Minimum | Maximum |
|---|---:|---:|---:|---:|
| Accuracy | 0.0574951171875 | 0.013827931893072555 | 0.03515625 | 0.078125 |
| Macro F1 | 0.028878112952777934 | 0.011239660008282382 | 0.013566794883495692 | 0.05956916016414224 |
| Micro F1 | 0.0574951171875 | 0.013827931893072555 | 0.03515625 | 0.078125 |
| Weighted F1 | 0.05622809969260868 | 0.014435751767567433 | 0.03231999654071052 | 0.0830556875735741 |

| Fixed prediction | Accuracy | Macro F1 | Micro F1 | Weighted F1 |
|---|---:|---:|---:|---:|
| Logistic Regression | 0.47265625 | 0.3282285417758491 | 0.47265625 | 0.44867298807667827 |
| KNN | 0.38671875 | 0.21134251452066 | 0.38671875 | 0.3211704880993108 |
| Majority vote | 0.15234375 | 0.009443099273607748 | 0.15234375 | 0.04028072033898305 |
| True labels | 1 | 1 | 1 | 1 |

Classifier scores match their previous fixed-split values. True labels uses the
solution intentionally by its API; it is a pipeline check, not a contender.

## Three-control scaling

Each seed's range uses its one random realization plus majority and true labels.
Every bound and scaled value matches the pinned reporting formula.

| Metric | Lower-bound control over 32 seeds | Upper control | Consequence |
|---|---|---|---|
| Accuracy | Random 32 times | True labels 32 times | Scaling varies |
| Macro F1 | Majority 32 times | True labels 32 times | Fixed-method scaling is constant |
| Micro F1 | Random 32 times | True labels 32 times | Same variation as accuracy |
| Weighted F1 | Majority 27 times; random 5 times | True labels 32 times | Variation when random becomes lower |

Scaled Logistic Regression accuracy ranges from 0.4279661016949153 to
0.4534412955465587; KNN ranges from 0.3347457627118644 to 0.3643724696356275.
Their scaled macro F1 stays at 0.3218244628536438 and 0.20382414690059295,
respectively. No denominator is zero. The shared positive affine transform
preserves within-metric order throughout.

This reconstructs a formula; it does not execute R rendering, downstream
missing-value handling or aggregate ranking. Pooling 32 simultaneous random
controls would define a different range and is not done.

## Truth intervention and old CLI

Cyclic rotation changes **237 of 256** row labels while preserving IDs, metadata
and marginals. Random(seed 0) and majority predictions remain byte-identical;
the positive control copies the altered truth exactly. These altered-control
predictions are neither scored nor used as anchors.

Rotation alone cannot detect use of label marginals. Negative-control source
inspection and the registered actual-read check add train/test-only evidence.
These are scoped checks, not a universal leakage proof.

With required inputs present, the old native executable warns that `--seed` is
undefined, succeeds and writes an unseeded output. An immutable amendment fixed
the earlier rejection expectation before either official campaign. The output
is retained, never scored, and excluded from seeded byte comparisons. The prior
missing-input probe is explicitly superseded, not presented as seed rejection.

## Fresh reproduction and retained files

`verify_repeats.py` confirms **137 byte-identical stable files**, including the
source dataset, three splits and rotated solution outside Git. **132 are small
result files:** 119 H5AD (43 predictions and 76 scores), ten JSON records and
three CSV tables. All 132 copied primary result files match both completed runs.

The five full-input H5AD files remain outside Git and are reproduced from the
pinned resource. The unseeded unknown-option prediction and its hash-bearing
JSON are excluded, as are timing/environment/path records and logs. Both runs
freshly clone/download inputs but reuse the same installed 31-package Python
environment; this is not independent-environment or biological replication.

## Reproduce the independent review

After executing pinned `reproduce.py` in two fresh work directories:

```bash
python verify_campaign.py /absolute/path/to/run1 --output /absolute/path/to/review1.json
python verify_campaign.py /absolute/path/to/run2 --output /absolute/path/to/review2.json
python verify_repeats.py /absolute/path/to/review1.json /absolute/path/to/review2.json \
  --output /absolute/path/to/repeat-review.json \
  --published-results /absolute/path/to/bundle/results
```

The optional last argument checks copied small outputs. These commands inspect
saved evidence and reconstruct reference values; they do not rerun native
components or fit models.

## Limits and status

This establishes optional component seeding, conditional control behavior and
scaling consequences on one small resource. It establishes no biological
generalization, accuracy improvement, new-study performance, new model or
LIFE-20002 solution. Prepared PCA/HVG and observed-label F1 semantics remain.

Native Viash execution is verified. Docker/Nextflow, hosted CI and human review
remain separate gates. Source/input/argument inspection is not OS isolation.
The verifier uses pinned NumPy for uniform streams; it does not independently
implement or statistically certify MT19937.

All scientific campaigns and reviewer jobs have completed. No reviewer process
remains running.

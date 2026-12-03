# Does wrist asymmetry add information about observed assisting-hand function?

In 50 participants with unilateral cerebral palsy, adding a bilateral wrist-activity asymmetry index to age and manual-ability level reduced held-out root mean squared error (RMSE) in the same-session Assisting Hand Assessment (AHA) from **9.57 to 7.00 AHA units**. The reduction was **2.56 units**, or **26.8%**. A stratified participant bootstrap with refitting gave a 95% interval of **0.94 to 4.59 units** for the reduction. Both models placed 22 of 50 participants within 5 AHA units of their video-rated score. [Study](https://doi.org/10.1186/s12984-019-0499-7) · [Public workbook](https://doi.org/10.5281/zenodo.4061996)

## Comparison

| Held-out comparison | Participants | Age and MACS, RMSE | Age, MACS and wrist asymmetry, RMSE |
| --- | ---: | ---: | ---: |
| All participants with unilateral cerebral palsy | 50 | 9.57 | 7.00 |
| MACS I | 16 | 8.23 | 6.38 |
| MACS II | 23 | 9.76 | 6.25 |
| MACS III | 11 | 10.87 | 9.05 |
| Under age 18, fitted and tested within that subset | 47 | 9.83 | 7.06 |

MACS is the Manual Ability Classification System. The three MACS rows use predictions from the same primary held-out folds. Mean absolute error decreased from 7.50 to 5.88 AHA units, with a gain of 1.63 units (bootstrap 95% interval 0.01 to 3.77). Absolute error was smaller for 30 of 50 people. Counts within 10 units rose from 35 to 42. Repeating the complete analysis after omitting each person gave RMSE gains from 2.29 to 2.76 units. The relative RMSE reduction interval was 11.5% to 39.4%. The 5- and 10-unit bands describe single-score prediction errors.

## Variables and validation

The public spreadsheet contains one row per participant, including 50 people with unilateral cerebral palsy, ages 3–25, and 50 typically developing participants. All affected participants had age, MACS I–III, wrist asymmetry and AHA available. The analysis accepts both text and numeric encodings of MACS. A certified rater scored the AHA from video. Participants wore an ActiGraph on each wrist during that same structured activity. We used the released one-second-epoch asymmetry index, expressed in percentage points. Each affected participant contributes one prediction to the primary result. Only aggregate results are distributed. [Measurement protocol](https://pmc.ncbi.nlm.nih.gov/articles/PMC6387534/) · [Source file](https://zenodo.org/records/4061996)

The clinical baseline was ordinary least squares with an intercept, linear age and separate indicators for MACS II and III. The augmented model added one linear wrist-asymmetry term. For each prediction both models fit the other 49 participants. Outcome, features, comparison, primary metric and sensitivity checks were fixed in the working plan before calculating performance. This was an internal analysis plan. The models used the same participants and had no fitted preprocessing, tuning or variable selection. The 50 typically developing rows all have an AHA field of 100 and were excluded from training and testing. The descriptive asymmetry–AHA correlation is −0.937 across both groups and −0.842 within the affected group.

For uncertainty, draw 4,999 bootstrap samples with replacement within MACS level, preserving the numbers in each stratum. Leave every copy of the held-out participant out of the training data, refit both models and compute paired changes, counting test participants according to their bootstrap multiplicity. Report the 2.5th and 97.5th percentiles. This interval is conditional on the observed severity composition and cohort. It approximates internal sampling uncertainty. Seed 20772 and all point estimates are in `result.json`.

## What this verifies for HLTH-20772

The parent card specifies comparison to an age-and-severity baseline and prediction of change in a validated motor outcome given corticospinal information and a therapy. The audit isolates the **functional measurement** part. A wearable output during an assessment carries information about a human-rated score beyond that baseline in this cohort. Lesion timing, corticospinal organization, a named intervention and follow-up AHA are absent from the workbook. Predicting recovery or treatment response still requires those paired longitudinal observations. Shared activity, age and severity range, unknown rater blinding to the accelerometers, and possible recruitment-site effects constrain transfer. The results give no estimate of sensitivity to within-person change, performance at home, or clinical interchangeability. [Card](https://unsolvedscience.org/problems/#HLTH-20772) · [Closed specification audit #2482](https://github.com/Okidoki9903/unsolved-science/pull/2482)

## Prior work

The source paper modeled movement summaries by diagnostic group and MACS. Subsequent work reported associations of AHA with clinic and daily-life asymmetry across both affected and typically developing participants. Another study predicted clinical scores from free-living sensor features. The numerical question here is the paired improvement from one same-session index above age plus categorical MACS in held-out affected participants from Zenodo 4061996. Search of the project feeds, PRs and scientific literature located no previous computation of this comparison. The closed audit #2482 and its copy in an open multi-card batch concern synthetic therapy-blind models. The project’s offline prior-art check returned no strong hit. Its online check found no strong hit and returned `unchecked` after external API errors. [2019 methods](https://doi.org/10.1186/s12984-019-0499-7) · [2025 clinical and daily-life associations](https://doi.org/10.1186/s12984-025-01601-3) · [2025 machine learning study](https://doi.org/10.1007/s10994-025-06950-7) · [Audit batch #3526](https://github.com/Okidoki9903/unsolved-science/pull/3526)

## Reproduce

Use Python 3.12 and curl. In this directory run

```sh
python -m pip install -r requirements.txt
OPENBLAS_NUM_THREADS=1 python audit.py /tmp/beani-actigraph.xlsx --fetch --out /tmp/aha-result.json
OPENBLAS_NUM_THREADS=1 python crosscheck.py /tmp/beani-actigraph.xlsx /tmp/aha-result.json
cmp result.json /tmp/aha-result.json
```

`audit.py` verifies the workbook SHA-256. `crosscheck.py` reads the raw workbook XML, uses three MACS intercepts with a different design parametrization, and explicitly builds each held-out training matrix in every bootstrap sample. It independently checks both primary errors, threshold counts, the under-18 analysis and all three bootstrap intervals. Floating-point arithmetic can vary at the last digits across libraries. The independent numerical check uses a tolerance. Dataset credit goes to Beani and colleagues, CC BY 4.0. [Pinned data version](https://doi.org/10.5281/zenodo.4061996)

# Fixed retrospective analysis plan — BIO-10085

Locked on 2026-12-02 after reading the published group results and workbook labels, before calculating individual-level effects or predictive scores. This is not a preregistration or an independent replication of the experiment.

## Question and measurement

Use the original 2023 righting-response observations in Matter's 2025 Scholar@UC archive (doi:10.7945/1qbt-dm02), associated with Shively-Moore, Matter & Guerra (PLOS ONE 2025; doi:10.1371/journal.pone.0328737). Do the measured orientations under a virtual location south of the winter destination predictably resemble those under a northern field, or show the opposite lateral deflection? Is an upward-righting baseline competitive?

Angles in this vertical assay are not free-flight compass bearings. Workbook labels place magnetic north at 90 degrees and magnetic south at 270 degrees; zero is upward. Thus reversal of the lateral component means reflecting theta to minus theta, not adding 180 degrees (which would predict downward posture). Do not describe an angular deflection across upright as a 180-degree flight reversal.

## Data and denominators

Preserve all 51 listed animal records, numeric observations, missing values and any date/status metadata needed to audit attrition. Check the two public files for duplication. Extract the original Master sheet and independently cross-check the Data and Results sheets. Use all numeric original south-condition observations for primary scoring, even if later observations are missing. Use every numeric original north-condition observation to calibrate reference predictions, holding out the entire target animal. Never turn repeated conditions into independent animals; no imputation of missing headings.

## Fixed predictions and primary score

For each held-out animal i, estimate a circular mean mu of northern-condition headings from all other animals with a numeric northern heading. Predict its southern-condition observation by (1) compass persistence, mu; (2) opposite lateral deflection after overshooting, minus mu modulo 360; (3) upright righting, zero degrees. Use circular absolute angular error, abs((observed-predicted+180) modulo 360 - 180), in degrees. No fitted scale, threshold, subgroup selection or model tuning. Report each candidate's mean error and paired differences. This is cross-individual retrospective validation, not a future-trial or future-cohort forecast, because the north observations were obtained after the south observations.

Use whole-animal bootstrap sampling, 100,000 replicates and seed 10085. Refit the north reference under each replicate's weights, excluding all copies of each held-out animal. Report percentile 95% intervals; these condition on this single cohort and common apparatus/sequence. Also report the original complete-case cohort as a sensitivity comparison, without changing the primary set. Ties and failures remain visible.

## Secondary checks

For the repeated three-condition complete cases, report circular means, resultant lengths, signed lateral components sin(theta), individual paired changes and bootstrap intervals. Compare destination-field results with the other fields but do not infer an absence of all map mechanisms from a non-significant difference. All butterflies experienced the same field order, so field and order are confounded.

For the later cold/fall comparison, report assignment and follow-up denominators first; compare the within-animal change in sin(theta) between observed groups. Resample animals within group. Describe this as a descriptive temperature-associated difference unless allocation randomization and missing outcomes are resolved. Report extreme missing-outcome bounds for group mean change, using the known pre-value if available and a missing post-value in [-1,1]. Do not impute mortality as a heading. Keep any protractor-resolution sensitivity clearly hypothetical if the archive lacks a repeat-scoring error estimate; use +/-5-degree independent uniform jitter only as a robustness check, not a confidence interval or claimed instrument resolution.

## Limits and output

No precise winter-location coordinates, no manipulation protocol, no raw source redistribution if its rights or content are unsuitable. Cite original archive, paper, primary sun-compass/flight studies and related upstream PR #2824. A compass observation cannot by itself identify a map, stopping rule, inherited destination representation, exact winter colony, or multigenerational navigation mechanism. If reference predictions fail against upright posture, retain that result. Produce code, clean angle/denominator tables, sources/hashes, a compact report, plots and independent numerical/packaging verification.

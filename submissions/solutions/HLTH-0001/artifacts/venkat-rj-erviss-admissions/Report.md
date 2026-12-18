# What can a first hospital report tell us about an admissions surge?

A model developed on COVID-19 hospital admissions detected 28 of 50 influenza surges and 11 of 30 RSV surges on the first eligible publication. The uncorrected first-report forecasts detected 14 and 3 on the same weeks. Neither method raised a false alert in the 170 influenza or 86 RSV non-surge weeks we could classify. A simple reporting-fraction correction detected 24 influenza and 13 RSV surges.

These are retrospective increases in reported admissions. A surge means that the mature count strictly exceeds 10, the prior four-week mean plus five and 130% of that mean. An alert requires the lower 5% forecast quantile to clear the same thresholds using the history available on the issue date. The result measures that rule's performance. Whether those increases warranted public-health action is a different question.

## First publication

WIS scores the five published forecast quantiles. Lower is better. Each scored country-week has equal weight. Coverage is the share of mature counts inside the model's nominal 90% interval.

| Cohort | Countries | Scored country-weeks | Model WIS | First report | Recent median | Reporting-fraction correction | Model coverage |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| COVID-19, development | 13 | 498 | 8.95 | 13.00 | 12.26 | 9.83 | 84.5% |
| Influenza, held out | 9 | 249 | 10.02 | 15.72 | 27.09 | 10.54 | 84.3% |
| RSV, held out | 5 | 153 | 4.75 | 5.94 | 8.00 | 4.54 | 84.3% |

Both held-out cohorts met the locally fixed criteria for WIS against the first report and recent median, coverage of at least 80%, positive recall and an observed false-alert rate below 5%. The stronger reporting-fraction model achieved lower WIS on RSV. In a paired time-block bootstrap, intervals for the WIS difference versus this stronger control included zero on both cohorts. The analysis has just 11 eight-week blocks per cohort. Countries and pathogens share reporting systems and seasonal effects. The observed false-alert counts cannot establish a sub-5% rate in future deployments.

## How soon did the alerts arrive?

A separate delay calculation includes only surges with a comparable report at all five weekly opportunities and complete prior counts. A missed surge counts as 35 days. The mean includes those misses. It applies to only 12 of 50 influenza and 12 of 30 RSV surges from the initial comparison.

| Cohort | Model, detected and mean days | First report | Recent median | Reporting-fraction correction |
| --- | ---: | ---: | ---: | ---: |
| Influenza, 12 surges | 8/12, 15.75 | 8/12, 19.25 | 0/12, 35.00 | 9/12, 14.33 |
| RSV, 12 surges | 12/12, 9.17 | 12/12, 15.50 | 0/12, 35.00 | 12/12, 9.08 |

The model alerted sooner on average than the uncorrected first report on both cohorts. The reporting-fraction correction was faster on both.

## How the replay works

We used 130 original ECDC ERVISS releases dated December 1, 2023 through November 27, 2026. The manifest records the permanent source URL, publication date and SHA-256 of each raw file. We extracted national all-age non-sentinel admissions for each pathogen. An absent report stays missing. ECDC cautions that reporting practices vary across countries and that a reporting-system transition introduced inconsistencies. [ECDC source and notes](https://github.com/EU-ECDC/Respiratory_viruses_weekly_data/tree/69ea14e6bb8900d9189140908acf2b06f2847be0)

For each issue week, use the earliest eligible release to estimate the previous completed week. Forecast only when the country's recent history is sufficient. The reference is the first publication 56 to 70 days after that initial release. Some issued forecasts never acquire a mature reference. Across all five issue opportunities, 1,090 of 1,344 influenza forecasts and 650 of 860 RSV forecasts could be scored. Fewer country-weeks have all counts needed to classify a surge.

For each country and update lag, the model learns from the most recent 52 matured targets and needs at least 12. It estimates the error of four possible starting counts, giving more weight to past weeks with similar admissions and the same initial-report availability. It combines quantiles on the count scale. New forecasts use only records available on their publication date. Replaying three truncated histories produced identical earlier forecasts, and a separate pinball-loss calculation reproduced the individual scores.

An earlier development model scored 12.84 on COVID-19 against 12.13 for persistence. That screen failed. Its 549 cases included repeated issue weeks. The revised evaluation deduplicates issue weeks and uses 498 first-publication cases. The development scores across those two studies cannot be compared directly. The later protocol and model hashes were recorded locally before scoring influenza and RSV. The holdouts share the original source archive and are retrospective. The repository's separate six-week public verifier has no maintainer-held hidden test implemented. We submit this work for review as an empirical reduction. A broader performance claim still needs comparison with independent forecast teams on matched targets. [Repository verifier](https://github.com/Okidoki9903/unsolved-science/blob/3659cd2/verifiers/hlth-0001-nowcasting/verify.py)

## Comparison with real-time forecasts in Germany

As a separate test, we scored a simple historical reporting-ratio estimator against the published KIT forecast and Hub median ensemble on 26 national Wednesdays in the first half of 2022. All three targeted that same day's seven-day rolling hospitalization total. The reference came from the original publication twelve weeks later. The German estimator differs from the ERVISS model above.

| Method | Seven-quantile WIS | 80% interval coverage | 95% interval coverage |
| --- | ---: | ---: | ---: |
| Historical reporting ratio | 365.95 | 16/26 | 19/26 |
| KIT simple nowcast | 314.44 | 26/26 | 26/26 |
| Hub median ensemble | 189.57 | 22/26 | 23/26 |

The original five-quantile specification produced zero matches because neither team published the 5% and 95% quantiles. Before comparing performance we changed scoring to the seven quantiles both teams published. Both teams beat the simple estimator. The German and ERVISS scores use different admission units, quantiles and model definitions. [Frozen German Hub archive](https://zenodo.org/records/7828604)

## Reproduce

From this directory, use Python 3.9 or later and curl. The first command retrieves the original ECDC data. The remaining commands run offline.

```sh
python3 replay_sources.py
python3 transfer.py COVID19
python3 transfer.py Influenza
python3 transfer.py RSV
python3 audit_transfer.py COVID19 Influenza RSV
```

The audit checks the frozen file hashes, individual scores, release cutoffs, three truncated histories and block-bootstrap intervals. Per-country results, matched and missing counts, and separate results for a missing first report are in the summary and audit JSON files. Reproduce the German comparison separately using Git.

```sh
git clone --bare --filter=blob:none --depth=1 --branch Release_2023-04-14 https://github.com/KITmetricslab/hospitalization-nowcast-hub.git german-archive.git
python3 german-hub/compare.py german-archive.git
```

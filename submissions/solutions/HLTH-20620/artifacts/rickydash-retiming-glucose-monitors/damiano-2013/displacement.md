# How much disagreement could local retiming remove?

Keeping every selected reading and requiring every reassigned pair to be at most **15 minutes apart** left **32.32 of 32.44 mg/dL**, or **99.64%**, of the original mean absolute disagreement. With unrestricted time separation the same observations could reach 21.79 mg/dL. The 15-minute window realized **1.10% of the improvement** available without a time limit. The nine complete visits from five adults supplied 11,371 pair observations. Each visit and device pair had equal weight. The previously specified 150-second initial alignment covered all twelve visits and all six adults. On that support the 15-minute reassignment retained **99.61%**. [Frozen extension protocol](https://github.com/RickyDash/unsolved-science/commit/6f4b7acb9153b9c442aaf576ad4a285b21fff27d) · [Cohort and original matching](./README.md) · [Primary study](https://doi.org/10.2337/dc12-0070)

| Maximum separation in reassigned pairs | Minimum MAD at two-minute initial matching (mg/dL) | Original MAD retained | Minimum MAD at 150-second initial matching (mg/dL) | Original MAD retained |
|---|---:|---:|---:|---:|
| Original pairing | 32.44 | 100% | 32.30 | 100% |
| 5 min | 32.44 | 99.99% | 32.30 | 99.99% |
| 10 min | 32.39 | 99.83% | 32.24 | 99.81% |
| **15 min** | **32.32** | **99.64%** | **32.18** | **99.61%** |
| 30 min | 32.08 | 98.89% | 31.91 | 98.76% |
| 60 min | 31.59 | 97.36% | 31.39 | 97.16% |
| Unrestricted separation | 21.79 | 67.15% | 21.85 | 67.63% |

The median smallest time horizon capable of attaining the unrestricted minimum was **19.85 hours** across the 27 primary visit–pair comparisons. In 26 of 27 it exceeded one hour. The sole exception was the Navigator–Seven Plus comparison in Figure 1, whose eleven original pairs already attained the unrestricted glucose minimum. The largest required horizon was 42.25 hours in one 48-hour visit. In the 36 comparisons on the full twelve-visit support, the median was 22.96 hours and the minimum was 9.20 hours. The critical horizon measures the time span needed to reorder the selected glucose values.

The initial tolerance determines which observations enter the analysis. The reassignment horizon then limits how far apart any two matched times may be on that fixed support. We allow a separate choice for each reading, allow crossings, and use every reading once. A real correction that crops endpoints, changes sample values, interpolates, or selects a different support answers a different question. The figure grid is approximately 12.95 seconds wide. The study used shared venous calibration. The 150-second sensitivity uses the previously specified tie-break for its two tied visit–pair comparisons. [Exact visit and pair results](./displacement-results.json)

## Independent verification

For 33 nonempty visit–pair comparisons at two-minute initial matching and 36 at 150 seconds, the code checked five fixed horizons. Every sparse assignment has feasible integer dual potentials whose objective exactly equals its cost. A separate parser and dense assignment solver reproduced all **345** optima. To certify the first horizon attaining the unrestricted floor, the code verifies an optimal matching at that radius and stores a set with too few possible partners one grid step earlier. The verifier recovered the neighborhoods independently and solved both boundary costs directly for all **69** critical radii. In 68 predecessor graphs the minimum was strictly higher. In the remaining graph a full time-feasible matching was already impossible. [Proof of the certificates](./displacement-proof.md) · [Independent verification](./displacement-verification.json)

Use the pinned software and PDF from the [original replay instructions](./README.md). Run the following commands from this directory.

```sh
python displacement.py paper.pdf results.json > bounded.json
cmp displacement-results.json bounded.json
python verify_displacement.py paper.pdf results.json bounded.json > certificate-check.json
cmp displacement-verification.json certificate-check.json
```

# Paired glucose readings from the Lausanne Multi-Sensor Study

Five participants in Lausanne wore a blinded Abbott FreeStyle Libre Pro on each arm. Across 4,496 pairs on 48 eligible participant-days, the average absolute difference was **0.35986 mmol/L** (6.47747 mg/dL). Even the best unrestricted reassignment within each day left **0.26703 mmol/L** (4.80648 mg/dL), or **74.20%** of the original gap. Limiting each new pair to 15 minutes left **100%**. On every eligible day only the original complete pairing was possible at that limit. The primary study used the bilateral sensors to compare parameters of its glucose-response model. [Phillips, Collet and Naef, 2023](https://doi.org/10.1016/j.crmeth.2023.100545) · [Protocol fixed before reading glucose](./protocol.md)

The first window that permitted another complete pairing was 19 or 20 minutes on every day. At one hour, 89.45% of the original mean difference remained. The median window needed to reach the unrestricted minimum was 8 h 45 min. [Thresholds, proof and independent verification](./windows.md)

## Data and alignment

We used the Model 1 “Historic Glucose (mmol/L)” column, the original glucose measurement returned by the device. The data dictionary identifies five people with two sensors. Across their ten streams the deposit contained 11,218 readings. Every reading had a unique whole-minute timestamp and a glucose value represented exactly in tenths of a mmol/L. The absolute day, absolute hour, experiment day plus time of day, and weekday origin agreed. The two other participants with paired filename suffixes had disjoint recording days. Their 2,716 timestamps were checked for coverage only. The GitHub release and Zenodo archive agreed byte for byte on all 14 files. [Data dictionary](https://github.com/naef-lab/MultiSensor/blob/fec85d8b3dd1929a87aca333b8a46bece52444d1/data/README.md) · [Zenodo release v1.0.0](https://doi.org/10.5281/zenodo.8028677) · [File hashes](./source.json)

Within each participant-day, the initial chronological matching maximizes the number of pairs within 450 seconds, then minimizes their total absolute time difference. The rule uses timestamps alone. It admits gaps and applies no glucose range restriction. The primary estimate requires 48 pairs per day. Of the 4,496 primary pairs, 3,441 were four minutes apart and 1,055 were five minutes apart. The five wearers supplied 8, 6, 11, 12 and 11 eligible days, with 723, 575, 1,022, 1,121 and 1,055 pairs respectively. No eligible day had tied optimal chronological matchings. The devices are recorded by their release suffixes. The result is symmetric in those suffixes. [Source coverage and daily digests](./results.json) · [Independent clock-distance counts](./verification.json)

For each eligible day we compare the observed mean absolute difference with two attainable minima using precisely the same readings. The 15-minute minimum permits any one-to-one match whose recorded times differ by at most 15 minutes. The unrestricted minimum pairs the glucose values in sorted order. Both preserve every observation in the matched sample. Each participant receives equal weight, as does each eligible day within a participant. Fractions are ratios of those cohort means. Leaving one participant out at a time gave 70.98%–76.80% for the unrestricted fraction. [Analysis](./agreement.py) · [Independent verification](./verify_lausanne.py)

| Initial tolerance | Minimum pairs per day | People | Days | Pairs | Observed mmol/L | Best within 15 min | Best unrestricted | Fraction left unrestricted |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 7.5 min | 48 | 5 | 48 | 4,496 | 0.35986 | 0.35986 | 0.26703 | 74.20% |
| 2 min | 48 | 0 | 0 | 0 | — | — | — | — |
| 5 min | 48 | 5 | 48 | 4,496 | 0.35986 | 0.35986 | 0.26703 | 74.20% |
| 7.5 min | 1 | 5 | 53 | 4,682 | 0.38506 | 0.38506 | 0.29365 | 76.26% |
| 7.5 min | 72 | 5 | 47 | 4,445 | 0.34062 | 0.34062 | 0.24576 | 72.15% |

The devices record about every 15 minutes. A measurement can individually be within 15 minutes of more than one reading on the other sensor. A complete alternative pairing requires a cycle of such exchanges. An independent directed-graph calculation found zero movable pairs across the 48 primary days. Thus the 15-minute answer follows from the sampling clocks alone. Unlimited reassignment also permits exchanges across many hours and is a mathematical bound on the recorded series. Five bilateral wearers and incomplete days limit population inference. Without a contemporaneous reference blood-glucose measurement these differences cannot identify the more accurate sensor or establish a physiological lag. The independent Minnesota bilateral cohort used a filtered glucose range, so the two estimates describe different samples. [Study methods](https://doi.org/10.1016/j.crmeth.2023.100545) · [Minnesota analysis](../tucker-bilateral/README.md)

## Reproduction

Run these commands from this directory with Python 3.12, NumPy 2.3.5 and SciPy 1.17.0. The last two comparisons should exit successfully. The verifier reconstructs clocks from fractional absolute days in the Zenodo archive, checks against the GitHub files, resolves chronological matches with a separate dynamic program, uses a dense assignment solver for restricted costs, and integrates the empirical distribution functions for unrestricted costs. It checked all 219 participant-day/tolerance cells, including 106 nonempty assignment problems, and all five sensitivity scenarios. Published outputs contain aggregates and digests. [Verification output](./verification.json)

```sh
python -m pip install -r ../tucker-bilateral/requirements.txt
python source.py raw --archive lausanne.zip
python agreement.py raw > replay.json
python verify_lausanne.py raw lausanne.zip replay.json > checks.json
cmp results.json replay.json
cmp verification.json checks.json
```

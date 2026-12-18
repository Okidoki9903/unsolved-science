# PHYS-0007 · C-Mod density-limit benchmark audit

The public C-Mod dataset contains 78 discharges with a labelled density-limit precursor, all from 2000–2009. Of the 2,255 discharges without that label, **2,252** came from 2014–2016. A rule using acquisition era alone gets **0.9993 shot-level AUROC** for whether a discharge ever received a precursor label. This measures how the teaching dataset was assembled. Only three acquisition days include both an affected discharge and a never-labelled control. [Pinned MIT PSFC dataset](https://github.com/MIT-PSFC/open_density_limit_database/tree/613257131aabfbcb301dacc429a8b3c0cfa9f858) · [C-Mod logbook example](https://www-internal.psfc.mit.edu/research/alcator/program/cmod_runs.php?run=1160513)

## Held-out acquisition days

The published tutorial's random row split reproduced **0.977 AUROC** for the two-feature linear SVM. All **2,333** test discharges also appeared in training. Restricting the test set to rows from affected discharges and holding out entire acquisition days gave **0.961** for the SVM and **0.971** for the untrained Greenwald fraction. This phase-classification result uses all available timestamps in the affected discharges. [Pinned tutorial](https://github.com/MIT-PSFC/open_density_limit_database/blob/613257131aabfbcb301dacc429a8b3c0cfa9f858/demo.ipynb)

I also compared the 100 ms before the first precursor label with the first 100 ms of the labelled phase. There were 52 eligible discharges across eight days. The other 26 had missing samples in either the evaluation windows or the needed 50 ms lookback. Models trained only on the paired windows from other days.

| Score | Within-discharge AUROC | Pooled AUROC | Same day and clock time AUROC |
|---|---:|---:|---:|
| Greenwald fraction | 0.999 | 0.740 | 0.735 |
| Tutorial SVM | 0.998 | 0.694 | 0.728 |
| Elapsed time | 1.000 | 0.641 | 0.500 |
| Physical variables, logistic regression | 0.858 | 0.624 | 0.623 |
| Physical variables plus 50 ms trend | 0.838 | 0.622 | 0.647 |

The within-discharge score rewards ordering an earlier time before a later one by construction. The same-day, same-clock comparison instead compares phases across different shots at the same elapsed discharge time. It includes 740 positive–negative row pairs across six days and weights each pair equally. In this sample, neither learned model improved on the Greenwald fraction by that measure.

## Three-sample alerts

I calculated the Greenwald fraction as \(\bar n_e\pi a^2/I_p\) in the dataset's units. The rule raises an alert once three consecutive 10 ms samples reach the threshold. Of the 78 affected shots, 73 had at least one observed time before the labelled onset. The threshold of one alerted in **19 of 73**, all after onset. No never-labelled discharge raised an alarm at that setting. [Greenwald density limit review](https://doi.org/10.1088/0741-3335/44/8/201)

A lower threshold of **0.60470**, set using only the 509 never-labelled discharges from 2014, fired in **64 of 73** older affected shots. It alerted by onset in only **6 of 73**. Among never-labelled discharges in the two later holdout campaigns, observed alert rates were below 5%, with both acquisition-day bootstrap intervals extending above 5%.

| Cohort | Never-labelled alerts | Rate | 95% acquisition-day bootstrap interval |
|---|---:|---:|---:|
| 2014 calibration | 25 / 509 | 4.91% | 0.69–10.22% |
| 2015 holdout | 23 / 640 | 3.59% | 0.71–7.36% |
| 2016 holdout | 42 / 1,103 | 3.81% | 1.59–6.67% |

The diagnostics use an interpolated, retrospective, single-device teaching dataset. Its narrow control overlap prevents a matched estimate of operating false-alert rates in the campaigns with density-limit events. The physical feature set also lacks the edge temperature and density profiles needed to evaluate the published edge-collisionality boundary. [Multi-device edge-collisionality study](https://doi.org/10.1088/1741-4326/ad90f0)

## Reproduce

Use the pinned Python 3.12 dependencies and the original data from MIT PSFC. The CSV SHA-256 is `c296028985f880cfa341030af0b54d7fe7092b639156281dba454b0926385318`.

```sh
python -m pip install -r requirements.txt
curl -fL https://raw.githubusercontent.com/MIT-PSFC/open_density_limit_database/613257131aabfbcb301dacc429a8b3c0cfa9f858/data/DL_DataFrame.csv -o DL_DataFrame.csv
python audit.py DL_DataFrame.csv results-replay.json
```

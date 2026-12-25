# Does one minute of calibration help a new EEG user?

A nine-electrode decoder identified left versus right fist imagery with **62.0% balanced accuracy without calibration and 63.2% after eyes-open calibration**. The paired gain was **1.20 percentage points** across 36 previously unseen volunteers. Its 95% interval ran from **−1.66 to +4.10 points**. The experiment leaves the benefit of adding this minute uncertain.

| Signal used to calibrate | Balanced accuracy | Change from no calibration | Paired 95% interval for change |
|---|---:|---:|---:|
| None | 62.03% | — | — |
| Eyes-open rest, primary comparison | 63.23% | +1.20 points | −1.66 to +4.10 |
| Eyes-closed rest | 62.06% | +0.03 points | −3.17 to +3.25 |
| Earlier unlabeled imagery run | 64.79% | +2.75 points | −0.46 to +5.91 |

![Calibration effects for individual volunteers and intervals for the mean](calibration-effects.png)

## What the comparison measures

All 109 participants met the prespecified eligibility rules. Seventy-three trained the model on 2,197 trials. The 36 people held out by participant ID contributed 1,080 test trials. Each arm used the same electrodes, scoring windows and learning algorithm. Each calibrated arm used 58 seconds of signal from a separate earlier run, allowing two seconds at the start of the minute for the filter to settle. Later test trials supplied no calibration information. The local [analysis specification](protocol.md) was written before scoring.

For the primary comparison, 15 people improved, 7 tied and 14 worsened. A paired sign-flip test gave *p* = 0.424. When training labels were shuffled within each person and run, the average score over 100 fitted models was 49.85%. Balanced accuracy gives equal weight to each class, and the reported mean gives equal weight to each person.

As a later sensitivity check, I refit after omitting six recordings flagged in earlier research. All six belonged to the training group. The mean eyes-open gain on the same test group became **0.91 points**, with a paired 95% interval of **−2.03 to +3.93**. [Published cohort exclusions](https://doi.org/10.1038/s41598-025-07427-2)

The participant intervals are conditional on one training split. Left and right visual cues coincided with the intended movements. The outcome measures offline cue discrimination within this dataset. Real-time device control, clinical use, and the contribution of imagery independently of the visual cue require different tests.

## Reproduce the result

Use Python 3.11. The data fetch downloads roughly 1.1 GB and checks all 545 original EDF files against the versioned release. The main analysis verifies each input again. The CSV files under `results/` contain the test predictions and participant scores.

```sh
python -m pip install -r requirements.txt
python fetch.py data
python analyze.py data replay
python analyze.py data quality-replay --quality-sensitivity
```

The signal processing follows common spatial patterns and Euclidean alignment. This is a bounded benchmark for the brain–computer interface catalog entry LIFE-20059. [Catalog source paper](https://doi.org/10.3389/neuro.01.015.2009) · [Spatial filters](https://pubmed.ncbi.nlm.nih.gov/11204034/) · [Euclidean alignment](https://pubmed.ncbi.nlm.nih.gov/31034407/)

Gerwin Schalk contributed EEGMMIDB v1.0.0 under the Open Data Commons Attribution License v1.0. The acquisition system is described by Schalk, McFarland, Hinterberger, Birbaumer and Wolpaw (2004). PhysioNet is described by Goldberger and colleagues (2000). [Dataset and terms](https://doi.org/10.13026/C28G6P) · [BCI2000](https://pubmed.ncbi.nlm.nih.gov/15188875/) · [PhysioNet](https://doi.org/10.1161/01.CIR.101.23.e215)

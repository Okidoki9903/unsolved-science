# How much does one labeled calibration run help a new EEG user?

Giving a fixed four-class motor-imagery decoder the new user's first 48 labeled trials raised next-session accuracy from **38.04% to 44.10%** across nine people. All nine improved. Training on just those 48 trials reached **44.95%**. The experiment supports personal calibration for this decoder while leaving the benefit of blending in other users' recordings uncertain.

| Training information | First-session target labels | Held-out imagery accuracy | Matched pre-cue accuracy |
| --- | ---: | ---: | ---: |
| Eight other users | 0 | 38.04% | 26.08% |
| Eight other users + first target run | 48 | 44.10% | 24.92% |
| First target run alone | 48 | 44.95% | 25.31% |
| Full target training session | 288 | 51.35% | 24.07% |

The original Graz dataset contains nine healthy volunteers, two sessions on different days, and four balanced cued classes. The experiment held out every participant's evaluation session from training. Each target contributed 288 evaluation trials. The 48 labels spanned approximately 6.4 minutes of the recorded task, excluding setup and breaks. Results are unweighted participant means. Chance accuracy is 25%. [Institute for Knowledge Discovery, Graz University of Technology](https://bnci-horizon-2020.eu/database/data-sets) · [BCI Competition IV dataset 2a description](https://www.bbci.de/competition/iv/desc_2a.pdf) · [Competition overview](https://doi.org/10.3389/fnins.2012.00055)

The four decoder conditions, primary comparison, held-out sessions, feature windows and bootstrap were recorded before fitting. For each of 22 EEG channels, the analysis used a two-second window, with 8–30 Hz filtering confined to that window. Trace-normalized, regularized log-covariance matrices provided a feature vector for each trial. The classifier assigned the nearest class mean. The hybrid gave the target and donor class means equal weight. The pre-cue analysis used the same pipeline with data from before the class cue. [Study protocol](protocol.md)

The primary gain was **6.06 percentage points** (paired participant bootstrap interval **+3.67 to +8.60**, 10,000 draws). Keeping the training sets fixed and excluding 224 flagged evaluation trials gave a **6.25-point** balanced-accuracy gain. The secondary difference between hybrid and target-only at equal label budget was **−0.85 points** (interval **−3.51 to +2.01**). Shared donor training limits the population interpretation of these intervals. The calibrated participants' accuracies ranged from 26.74% to 64.93%. Pre-cue scores check timing leakage, while ocular, muscular and visual contributions to post-cue scalp EEG remain possible. [Participant results](scores_by_participant.csv) · [Primary and secondary estimates](summary.json) · [Equal-budget contrast](secondary_contrasts.json)

LIFE-20059 includes broader questions about clinical interfaces, feedback and long-term use. This study measures an offline cross-day calibration cost. An earlier catalog audit defines closed-loop requirements, while PR 3830 tests one minute of *unlabeled* calibration on EEGMMIDB. Those results use different tasks, people, electrodes and label budgets and cannot establish a numerical ranking across studies. [Clinical benchmark audit](https://github.com/Okidoki9903/unsolved-science/pull/180) · [Unlabeled calibration study](https://github.com/Okidoki9903/unsolved-science/pull/3830) · [Original BCI grand challenges article](https://doi.org/10.3389/neuro.01.015.2009)

## Reproduce

```sh
python -m pip install -r requirements.txt
python reproduce.py scratch
```

To use an existing copy of the 18 source MAT recordings, pass `--data /path/to/recordings`. The program checks all file hashes, extracts the two windows, fits every comparison, calculates the intervals, and independently checks the results. The public source files total about 780 MB. Individual recordings, derived trial features, per-trial predictions and fitted arrays are written only to the chosen local scratch or source directory. This bundle distributes analysis code and aggregate results. The original recordings are provided by Graz under CC BY-ND 4.0. [Provider and attribution](https://bnci-horizon-2020.eu/database/data-sets) · [Source file manifest](data_manifest.json)

The independent implementation checked all 5,184 original trial indexes, labels and artifact flags. It recalculated 432 raw EEG windows with a different covariance and matrix-logarithm implementation and verified 20,736 model predictions after refitting 72 conditions. A release replay from all 18 original files reproduced the aggregate results. [Independent numerical receipt](verification.json) · [Window and channel checks](preprocessing_verification.json)

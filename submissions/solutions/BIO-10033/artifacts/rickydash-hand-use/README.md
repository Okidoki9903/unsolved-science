# How well does infant grasping predict later hand use?

In 90 children followed from infancy into toddlerhood, grasping preference at 6–14 months predicted a modest amount of later hand use in a different task. Holding out each entire enrollment wave, a linear model reduced root-mean-square prediction error from 0.499 to 0.452 on a hand-use index ranging from −1 to +1. The paired reduction in root-mean-square error (RMSE) was 0.047, with a 95% bootstrap interval of 0.008–0.093, conditional on these three waves. The direction of improvement held in all three waves. [Infant study](https://doi.org/10.1002/icd.2468) · [Toddler study](https://doi.org/10.1037/dev0000900) · [Public study data](https://osf.io/v7r9g/)

![Held-out prediction errors for the three waves and the separate late-age comparison](hand-use-prediction.png)

## What was predicted

The earlier task recorded which hand acquired an object. At 18–24 months, the measure recorded which hand manipulated an object while the other hand stabilized it. Both papers define the index as (right actions − left actions) / (right actions + left actions). The two archives contain the same 90 unique child identifiers, with 799 infant visits and 618 toddler visits. Each available monthly index had equal weight within the child. Each child had equal weight in the pooled comparison. The three enrollment waves contained 35, 34 and 21 children. No individual data are included here. [Original measurements and codebook](https://osf.io/v7r9g/)

| Held-out group | Children | Mean from training waves | Carry infant index forward | Fit on infant index |
|---|---:|---:|---:|---:|
| Wave 1 | 35 | 0.497 | 0.526 | 0.474 |
| Wave 2 | 34 | 0.464 | 0.496 | 0.421 |
| Wave 3 | 21 | 0.553 | 0.392 | 0.465 |
| All three waves | 90 | 0.499 | 0.486 | 0.452 |

Entries are RMSE. The fitted model’s mean absolute error was 0.372 versus 0.424 for the training-wave mean. The two measured age-window means correlated at 0.420. None of 10,000 permutations that reassigned infant indices among children within the same wave matched the observed RMSE gain (plus-one p = 0.00010). Keeping the later scores continuous mattered. Sixty-nine children had a positive later mean and 21 had a negative mean. Predicting right for everyone gave 76.7% accuracy. The fitted model gave 75.6% and identified only one of the 21 later left-preferring children. Carrying forward the sign of the infant index identified eight of the 21, with 71.1% overall accuracy.

## Timing, task and the earlier published sample

Among the same 88 children with sufficient observations in three shorter windows, the RMSE for predicting bimanual use at 22–24 months was 0.471 using grasping at 12–14 months, and 0.259 using bimanual use at 18–20 months. The paired difference was 0.212 (95% conditional interval 0.134–0.298). The more recent predictor also used the same task. These data cannot separate recency from task continuity.

An earlier paper printed mean hand percentages for 38 children. Applying the full 90-child regression to that published table without refitting gave RMSE 0.470, versus 0.486 for the 90-child training mean. The correlation within the earlier table was 0.255. Participant overlap between publications is unverified, so the table is reported separately. The results delimit the persistence of behavior across these measurements. They leave the biological origin of right-handedness open. [Nelson et al., Table 4](https://doi.org/10.1016/j.infbeh.2013.01.009)

## Reproduction

Use Python 3.13 with requirements.txt. The command below retrieves four hash-pinned public sources and produces aggregate results, a figure and an independent verification receipt. The raw archive files remain in the local cache. The independent implementation recovers the source column names from the authors’ dictionary, recalculates the held-out predictions, and evaluates each bootstrap and permutation through individual prediction residuals.

```sh
python -m pip install -r requirements.txt
python reproduce.py cache rerun
```

The main protocol was recorded after checking field definitions and completeness and before calculating cross-age associations. The 2013 table comparison was added after the primary analysis. The resampling intervals quantify uncertainty across children within these observed waves. Transfer to a new population, enrollment design or hand-use task needs independent observations.

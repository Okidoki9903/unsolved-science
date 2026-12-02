# What repeated temperature measurements say about a long-term decline

In a longitudinal study of Tsimane adults in Bolivia, 1,224 people had two examinations at least a year apart with the same clinician, thermometer method and wet/dry season. Their recorded temperatures fell by an average of **0.154°C** between the two visits. The median interval was **2.05 years**. The fitted trend was **−0.596°C per decade**. One clinician contributed **1,161 of these people and 99.09% of the slope's time weight**. The archive therefore measures change within these encounters much more precisely than it establishes agreement across clinicians. [Study by Gurven, Kraft and colleagues](https://doi.org/10.1126/sciadv.abc6599) · [Original study data and dictionary](https://osf.io/3q4nw/)

![Paired trends under alternative matching rules and calendar coverage of thermometry methods](results/matched-temperatures.png)

## How the matched comparison works

The published study describes 17,958 observations from 5,481 people. Its complete-case analysis and public release contain 16,830 observations from 5,370 people. We used the public release, which includes an anonymous person code, clinician code, measurement method, season, date and temperature. The source dictionary gives age in five-year bands and identifies mean ambient temperature from a local weather station. The original authors had continuous ages. [Primary study, Table 1 and methods](https://doi.org/10.1126/sciadv.abc6599) · [Data dictionary](https://osf.io/download/am4vn/)

We excluded all eight records on the four person–dates with multiple records. For each eligible person, we compared the two visits furthest apart that matched on clinician, method and season. The earliest start date broke ties. The dates were chosen without using temperature. The primary pairs ranged from 2006 to 2018 and used tympanic thermometers at both visits. The source records the method class. It supplies no identifier for a particular physical instrument.

For each pair, let $h_i$ be the elapsed time in years and $d_i$ the later temperature minus the earlier temperature. The reported slope is $10\sum_i h_i d_i/\sum_i h_i^2$ in °C per decade. It describes the measured intervals expressed on a common scale. The first and last means were 36.914°C and 36.761°C. The middle half of intervals ranged from 1.35 to 3.16 years. Giving equal weight to each person's own slope instead yielded −0.668°C per decade, and the median individual slope was −0.525. A paired regression that also included the change in ambient temperature yielded −0.607.

| Pair-selection rule | People | Matched clinicians | Median years apart | Slope in °C per decade |
| --- | ---: | ---: | ---: | ---: |
| Same clinician, method and season | 1,224 | 6 | 2.05 | −0.596 |
| Also in the same five-year age band | 783 | 6 | 1.80 | −0.451 |
| Same calendar month in place of wet/dry season | 524 | 5 | 1.97 | −0.649 |
| Minimum separation of two years | 629 | 1 | 3.13 | −0.590 |
| Same method and season, clinician can change | 3,322 | — | 5.01 | −0.525 |

The two-year restriction used a 731-day minimum. The recorded conditions available for matching change along with the number of people. No oral–oral pair met the primary criteria.

## Why the uncertainty depends on who is resampled

Resampling the 1,224 people gave a 95% percentile interval of **−0.701 to −0.490°C per decade**. This calculation keeps the observed mix of clinicians approximately fixed. We separately enumerated all $6^6=46{,}656$ ordered, equal-probability, with-replacement resamples of the six clinician groups. With all of each clinician's people kept together, the 95% percentile interval was **−2.575 to +2.760°C per decade**. The probability that the largest contributor is omitted in such a resample is 33.49%. This is a descriptive sensitivity to the six observed groups. It offers limited precision for extrapolating to other clinicians.

Leaving out each clinician in turn gave primary slopes between −1.506 and −0.580°C per decade. The five groups remaining after dropping the largest contributed only 63 people and 0.91% of the original squared-time weight. The leave-one-out and bootstrap results ask different questions. A bootstrap can repeatedly select small groups while omitting the largest. Under the calendar-month comparison the largest clinician contributed 512 of 524 people. Removing that clinician reversed the point estimate in the 12 remaining pairs. Every eligible pair at the two-year minimum came from one clinician.

## Measurement method and the historical US comparison

The archive has 1,098 oral visits through 28 June 2006 and 15,732 tympanic visits beginning 7 July 2006. Although 940 people appear under both methods at some point, the dataset has **zero dates and zero calendar months** on which both methods appear. A regression on all visit temperatures gave −0.541°C per decade. Adding an oral indicator gave −0.563. Its fitted method offset relies on the assumed shape of the time trend across the change in equipment. There is no simultaneous calibration comparison. Gurven and colleagues reported an adjusted date coefficient of −0.054°C per year in models 2 and 3 of Table 1. Their published analysis included different covariates and a different selection of measurements from the matched comparison. [Primary study](https://doi.org/10.1126/sciadv.abc6599)

The separate US analysis by Protsiv and colleagues reported about −0.02°C per later birth decade within the historical Union Army veteran cohort. Across three US cohorts they reported about −0.03°C per birth decade, with an estimated 0.59°C difference across 197 birth years in men. These are published aggregate results. We did not reproduce the historical individual measurements. The historical archive includes surgeons' examination records and has its own access agreement. [US study](https://doi.org/10.7554/eLife.49555) · [NBER archive](https://www.nber.org/research/data/union-army-data-set)

The historical estimate at fixed age and the Bolivian repeated-person estimate describe different quantities. With continuous age $A$, calendar time $P$ and birth time $B$ in the same units, $A=P-B$. A fitted predictor $\beta_A A+\beta_B B$ can equivalently be written $(\beta_A-\beta_B)A+\beta_B P$. Coarse birth decades additionally omit position within the decade. In a comparison of two visits for one person, $\Delta A=\Delta P$ and $\Delta B=0$. If the underlying age and period slopes are $a$ and $p$, then the paired change estimates their sum $a+p$. Any pair of slopes $(a+c,p-c)$ gives exactly the same within-person prediction. Matching the recorded age band leaves this identity intact.

The matched result rules out a switch from oral to tympanic between the two endpoints as the sole source of the observed change in those pairs. Aging, changes in who reattended, time of day, changes in health, and changes in physical instruments within the tympanic method are still possible explanations. A cause shared by the historical US data and the modern Bolivian data remains an open question.

## Reproduction and independent checks

The entry point downloads the published file locally from OSF and verifies its SHA-256. The data file contains person-level study records. The released analysis package contains aggregate output only. A separate SQLite implementation joins every eligible pair of visits and selects one per person. It checks seven matching variants, two all-visit regressions, method coverage, clinician concentration, ambient adjustment, and the exact clinician bootstrap. The original protocol records the choices fixed before calculating new temperature effects. The exhaustive bootstrap and clinician weight shares were added to interpret the initially observed concentration.

```sh
python -m pip install -r requirements.txt
python reproduce.py cache/temperature_data.csv rerun
```

The output includes the aggregate calculations, an independent verification receipt, the benchmark and the figure. [Original data](https://osf.io/3q4nw/) · [Historical specification audit](https://github.com/Okidoki9903/unsolved-science/pull/3673)

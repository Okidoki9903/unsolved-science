# Can an unfertilized grassland response predict visible reproduction under three simultaneous treatments?

At two Norwegian grassland origins we withheld all 14 turfs that combined a downslope transplant, intensive clipping and positive nitrogen addition. A forecast that carried the transplant-by-clipping interaction from unfertilized blocks into those turfs had a mean absolute error of 3.43 visibly fertile taxa per turf at Joasete and 7.57 at Liahovden. The corresponding errors from predicting no change since the baseline census were 2.71 and 3.71. The observations concern buds, flowers or seeds visible at the census in a 25 × 25 cm area.

## Field design and endpoint

The ThreeD experiment had ten blocks at each origin. Half the turfs were moved one site downslope at the end of August 2019. Home controls remained in place. Clipping and fertilization ran in 2020–2022. In each block we used the four combinations of home or transplanted vegetation and uncut exclosure or intensive clipping. Nitrogen was assigned at block level with placement constraints to limit contamination. Three blocks per origin received zero. The other seven received 0.5, 1, 5, 10, 50, 100 or 150 kg N per hectare per year. There was one compound test turf per positive-dose block. [Experiment and methods](https://doi.org/10.1038/s41597-025-06503-6) · [Data archive v003, CC BY 4.0, Halbritter and colleagues](https://doi.org/10.5281/zenodo.17301125)

The primary endpoint is the change from 2019 to 2022 in the number of distinct named vascular plant taxa with a positive fertile flag in any subplot. The field definition includes buds, flowers or seeds. Records identified to a genus or qualified by the observers are retained as recorded. Anonymous “Unknown” labels are excluded from the primary count. No feature comes from the post-treatment response of a held-out turf. These are retrospective combination holdouts. Comparator turfs sampled in 2022 were available to the forecast.

## Forecast

Within each positive-dose block let A be the change on the home uncut turf, B on the home intensively clipped turf and C on the transplanted uncut turf. The additive forecast is B + C − A. In each zero-dose block measure the difference between the observed transplanted/clipped response and that block's additive forecast. Average these three differences within origin and add the result to every positive-dose forecast there. This transfers a two-factor interaction into the previously withheld three-factor combination. Positive-dose observations contribute comparators for that particular dose. The analysis makes no assumption of a linear response to fertilizer.

| Origin and transplant direction | Observed mean change | Mean signed forecast error | Transferred-interaction MAE | Additive MAE | No-change MAE |
| --- | ---: | ---: | ---: | ---: | ---: |
| Joasete to Vikesland, subalpine to boreal | −2.71 | +1.33 | 3.43 | 3.00 | 2.71 |
| Liahovden to Joasete, alpine to subalpine | −3.71 | +6.05 | 7.57 | 7.43 | 3.71 |

Units are named, visibly fertile taxa per turf. Signed error is forecast minus observation. All seven positive doses receive equal weight. Thirteen target turfs declined and one was unchanged. The fitted interaction corrections were +2.33 taxa at Joasete and +0.33 at Liahovden. Deleting one zero-dose calibration block at a time gave transferred MAEs of 2.86–4.43 and 7.00–8.07. Deleting one target block at a time gave 2.89–3.89 and 6.78–8.56. These are sensitivity ranges over actual blocks. The experiment has two origin sites and one block per positive dose at each origin.

## Checks that affect interpretation

* Predicting the 2022 level from the other 2022 turfs changed the transferred MAEs to **1.24 at Joasete and 5.81 at Liahovden**. Carrying the pre-treatment count forward still had errors of 2.71 and 3.71. The relative performance at Joasete therefore depends on whether comparator turfs' baseline differences enter the forecast.
* As a diagnostic after the primary analysis, bounding the predicted final count below by zero gave change-score MAEs of 2.76 and 7.19. Omitting Carex, which was spared early clipping in 2021–2022, gave 3.57 and 8.43. Including anonymous labels gave 3.43 and 7.43.
* We found 274 recorded species–subplot presences without a matching fertility status, across 39 of 160 turf-years. For 38 turf-years unscored statuses could add named taxa to the count. predictions.csv bounds each signed error over every possible 0/1 completion among recorded taxa. The bounds do not cover plants missed entirely. One 2019 Carex fertility flag lacks a corresponding presence row and one species–subplot had both a zero and a positive flag. The rule counts an explicitly positive record once per taxon and turf. One held-out turf had records for 24 of 25 subplots in 2022. It remains in the fixed target set.
* A different implementation counted raw records in a data frame and fit 31 independent columns per origin to the 33 training turfs. The design has block-specific intercepts and main effects and one shared transplant-by-clipping coefficient. It reproduced every held-out predicted change and observation, and both post-only origin errors. Its design matrix never includes target outcomes in the fit.

## Scientific limits

Transplantation combines excavation, a different site, temperature and moisture. The home control was never excavated. The three positive dimensions describe the held-out experimental setting. They do not identify an isolated temperature effect. Each origin has one destination site. Half the alpine turfs were moved to Joasete, which also supplied the subalpine origin.

Target census dates differed by origin and year. Joasete-origin targets were censused July 2–11 in 2019 and June 30–July 5 in 2022, while home controls there were censused August 8–11 in 2022. Liahovden-origin targets were censused August 20–27 in 2019 and August 8–11 in 2022. The authors timed sampling to vegetation development and to clipping, and reported an accidental early full fertilizer dose at the lowest site in 2020. Clipping can directly remove reproductive structures. The result is a prediction error for recorded structures on those visits. It cannot identify annual seed production, pollination success, seasonal fertility, or a biological three-way interaction independently of timing and baseline sampling noise.

## Prior art and validation status

The project card poses an umbrella question. Audit #3084 highlights non-identifiability of responses to compound exposure from single exposures. The ThreeD descriptor documents the sampling and public files. A published analysis from the experiment examines functional traits. The present test specifies the organism group, census window, measured response, withheld combination and error in taxa per turf. We found no prior report of this specific holdout and endpoint. Both project prior-art modes ran before analysis. The optional offline index was empty and several online APIs failed. Exact primary-source and upstream searches supplement those reports. [Merged audit](https://github.com/Okidoki9903/unsolved-science/pull/3084) · [Prior functional-trait analysis](https://doi.org/10.1111/jvs.70061) · [Project research questions](https://betweenthefjords.w.uib.no/three-d/)

## Reproduction

Run from this directory using Python 3.12. The primary program uses the standard library. The independent least-squares implementation uses the two pinned packages. Derived files preserve all 160 turf-year counts and all 14 held-out observations and predictions.

```sh
python analyze.py /tmp/threed-v003.csv --fetch --out-dir /tmp/threed-reproduction
cmp turfs.csv /tmp/threed-reproduction/turfs.csv
cmp predictions.csv /tmp/threed-reproduction/predictions.csv
cmp metrics.json /tmp/threed-reproduction/metrics.json
python check_model.py /tmp/threed-v003.csv
```

The attached field prediction concerns an independent repeat of the alpine-origin experiment. Its outcome remains open. The archived check is evidence about a specific forecasting rule and sample.

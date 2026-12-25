# Do warmer summers anticipate Hubbard Brook seed crops eight years beyond the original fit?

A temperature cue selected in a 1998–2016 study improved one-year-ahead predictions for sugar maple and American beech in a later Hubbard Brook field series. Across 2017–2024, mean absolute error fell from 2.195 to 1.491 for maple and from 1.209 to 0.814 for beech on the log(1 + seeds/m²) scale. The beech model also uses the preceding crop. Its improvement over a model using the preceding crop alone was 0.053 log units. The results describe eight shared weather years at one forest.

## Field measurements and spatial support

Cleavitt and Fahey compared models for seedfall in two reference areas at Hubbard Brook. Their lowest-AICc structures were the difference in temperature between the two preceding summers for sugar maple, and that difference plus the previous crop for beech. Each summer index summed the mean temperatures in June, July and August across stations 1 and 6. The investigators describe both the original field layout and the separate calcium-treated watershed. [Original paper](https://doi.org/10.1139/cjfr-2017-0096) · [Author manuscript and supporting information](https://hdl.handle.net/1807/77662)

For this time-transfer test the response is the annual observed seed density displayed by the site's Forest Composition chapter. The field program counted seeds from litter traps, whose nominal catch area was 0.1 m². We extracted the two species' numeric bars from the authors' archived interactive figure. Their plotting code removes the Throughfall site (TF) and averages the remaining records by year. The field metadata list Bear Brook, Watershed 1, Watershed 5 and Throughfall. The display can include treated land, and the composition of the displayed mean may change over time. All 32 displayed years from 1993 through 2024 are included in the archive. [Published field graph and processing code](https://github.com/HBR-LTER/OnlineBookGraphs/tree/4f55323b4995e17d78ed336a2c197afa1e94fc8c/chapters/forest_composition) · [Fahey and Cleavitt seed data, version 4](https://doi.org/10.6073/pasta/19e69d787124d60ccdfede1b5b813061)

The weather input is the daily mean of Daymet gridded maximum and minimum air temperatures, sampled at the USDA coordinates for weather stations 1 and 6. The two 1-km cells have elevations of 541 and 703 m. For each cell we used the full June, July and August calendar months, including the correct day-of-year offsets in leap years. We summed the three monthly means and averaged that sum across the two cells. For seed year *y*, the cue is the difference between summers *y*−1 and *y*−2. Station observations and interpolated grid cells represent different spatial scales. [USDA station metadata, version 18](https://doi.org/10.6073/pasta/89803939a087b2957a5fa84a50a8d864) · [Daymet V4 R1](https://doi.org/10.3334/ORNLDAAC/2129)

This is a test of the published predictor structures on the series available to field users. The coefficients were recalibrated to that series and those two grid cells using only 1998–2016. The direct EDI service declined anonymous raw-file access in this environment. Consequently, the through-2024 result is available only for the published aggregate. A comparison of seed production on calcium-treated and reference watersheds through 2017 has already been published. Co-Mast also describes a shorter trap-level harmonization. MASTREE+ V2's Hubbard Brook reference and treated indices come from the original Figure S1 and end in 2016. [Earlier watershed study](https://doi.org/10.1111/1365-2745.13687) · [Co-Mast field harmonization](https://doi.org/10.5061/dryad.69p8cz98q) · [MASTREE+ V2](https://github.com/JJFoest/MASTREEplus/tree/c758085c67c543e9202f57644369d40e2866edda/Data)

## Held-out results

All regressions include an intercept. Both the outcome and the previous crop enter on the natural-log(1 + density) scale. The primary benchmark always predicts the training-period mean on that scale. A yield in the previous year is allowed when predicting the next. Held-out outcomes were excluded from estimation of the coefficients. The analysis design is in `design.txt`. It was documented before fitting and was not prospectively registered during the measurement years.

| Species | Model | Held-out MAE on log scale | MAE after back-transformation, seeds/m² |
| --- | --- | ---: | ---: |
| Sugar maple | Training mean | 2.195 | 116.06 |
| Sugar maple | Temperature cue | **1.491** | **89.38** |
| Sugar maple | Previous crop regression | 1.644 | 100.80 |
| Sugar maple | Cue + previous crop | 1.416 | 88.85 |
| Sugar maple | Repeat previous crop | 3.568 | 195.80 |
| American beech | Training mean | 1.209 | 20.62 |
| American beech | Temperature cue | 0.891 | 15.27 |
| American beech | Previous crop regression | 0.867 | 14.01 |
| American beech | Cue + previous crop | **0.814** | **12.94** |
| American beech | Repeat previous crop | 2.003 | 36.03 |

The two prespecified models reduced error by 32.1% and 32.6% against their training means. Model error was smaller than the mean's error in six of eight maple years and five of eight beech years. Each species had a rank correlation of 0.524 between the temperature cue and observed seed density in these eight years. Removing any one year left the error advantage over the mean positive for both species. The maple advantage ranged from 0.470 to 0.928 log units and the beech advantage from 0.287 to 0.591. Each range measures sensitivity to removing one year.

Using either single grid cell preserved the advantage over the training mean. The range of improvements was 0.689–0.721 log units for maple and 0.391–0.399 for beech. Fitting directly in seeds/m² and flooring negative predicted densities at zero gave MAEs of 75.23 versus 106.35 for maple and 12.66 versus 18.59 for beech. The log-model back-transformations above use the same zero floor and omit a smearing correction. They estimate a typical crop on that scale.

The 19 training years and eight successive evaluation years come from one forest. Neither two species nor multiple traps and two weather cells provide extra independent climate histories. Summers and successive crops can be serially dependent. The observational cue cannot distinguish temperature induction, stored resources, correlated weather, changes in stand composition or seed dispersal. The response is seed deposition. Germination and subsequent seedling establishment were outside these measurements.

## Reproduction and future field test

```sh
python analyze.py --out-dir /tmp/hubbard-model
python verify.py
python extract.py /tmp/hubbard-source --fetch --output /tmp/hubbard-annual.csv
python verify.py --raw-dir /tmp/hubbard-source
```

The primary fit uses `annual.csv` and the pinned NumPy version. `predictions.csv` contains every model output for each species and year. The independent check uses rounded tooltip values from the field graph, daily Daymet rows, separate calendar calculations and closed-form centered regression. It reproduced 64 field values, 58 station summers, 96 held-out predictions and 12 model errors. The offline ZIP preserves the tooltip values and both complete daily weather extracts. A fresh download of the three original sources reproduced all three result files byte for byte.

For the eight crop years 2027–2034, retain the frozen maple coefficients, the TF exclusion and the original historical-mean forecast. Publish each year's expected log seed density using data available before the crop. Report both absolute errors after field counting. The directional prediction fails if the mean error of the temperature forecast is at least as large as that of the historical mean. Any change in trap composition or counting rules must accompany the results.

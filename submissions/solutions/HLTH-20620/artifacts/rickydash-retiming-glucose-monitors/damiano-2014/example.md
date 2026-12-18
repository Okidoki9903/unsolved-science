# Individually timed monitor agreement in the Boston article's example

Boston University's copy of Damiano et al. contains 1,729 separately plotted five-minute monitor readings for the participant selected by the authors for Figure 1A. The same 48-hour experiment is supplemental figure 8 of 24. At the prespecified two-minute initial matching tolerance, the three device comparisons produced **1,088 pair observations**. Giving each comparison equal weight, absolute disagreement averaged **21.4390 mg/dL**. The best complete reassignment within 15 minutes retained **21.3518 mg/dL (99.59%)**. Unrestricted reassignment of the same readings retained **13.4621 mg/dL (62.79%)**. A reading can enter two comparisons. This result is for the source-selected participant. [University PDF, page 5](https://sites.bu.edu/bionicpancreas/files/2014/07/G4__Enlite__Nav_comparison_Damiano_JDST_2014.pdf#page=5) · [Published study](https://doi.org/10.1177/1932296814532203) · [Protocol](https://github.com/RickyDash/unsolved-science/blob/ba6635676e0caef2386314a0e46db1092f13a274/submissions/solutions/HLTH-20620/artifacts/rickydash-retiming-glucose-monitors/damiano-2014/protocol.md)

| Initial time support | Navigator–G4 | Navigator–Enlite | G4–Enlite | Original MAE | MAE with 15-minute window | Unrestricted MAE |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 8 figure-grid intervals | 0 | 0 | 576 | — | — | — |
| 2 minutes (9 intervals) | 89 | 423 | 576 | 21.4390 | 21.3518 | 13.4621 |
| 10 intervals | 527 | 576 | 576 | 22.7492 | 22.6035 | 13.8901 |
| 150 seconds (11 intervals) | 576 | 576 | 576 | 22.7894 | 22.6250 | 14.0231 |

One horizontal figure-grid interval is 12.94964 seconds. The grid is common to all three traces. Initial matching uses time alone to maximize the number of one-to-one chronological pairs, then minimize total absolute time separation. Each optimum in the table is unique. At 150 seconds, the two cost fractions are 99.28% and 61.53%. The large change in coverage at neighboring grid intervals matters more than the apparent precision of a two-minute cutoff. All three comparisons must have support for an experiment-level average. [Exact pair counts and integer assignment costs](./example-results.json)

## Source recovery and checks

The plotted 18:00 to 18:00 interval covers 48 hours and 13,344 horizontal figure-grid intervals. The primary parser locates 49 hour marks and checks their linear spacing. Five labeled glucose ticks calibrate the vertical coordinate. It reads individual black circle, blue plus and green square symbols. After removing the legend swatches, each of G4 and Enlite has one reading before the first tick and one after the last. The nominal 48 hours contain 577 Navigator, 576 G4 and 576 Enlite marks. These counts, the rounded means and standard deviations, and all six range endpoints match the printed legends. Maximum residuals from the recovered grid are below 0.10 of a horizontal interval and 0.09 mg/dL. No native acquisition files or participant calendar dates were available. The source uses a common venous calibration reference and postprocessed Enlite values. [Legend audit and the article-caption discrepancy](./README.md) · [Primary parser](./example.py)

A separate Poppler rendering uses the white interiors of the circles and squares and the vertical strokes of the blue pluses. It calibrates glucose with the horizontal reference lines and time with the labeled-axis ticks. Both parsers reproduce the same SHA-256 over the device-labeled time and glucose pairs. A suffix dynamic program independently checked all twelve timing comparisons. A dense assignment calculation checked each positive-support 15-minute optimum against the sparse solver with an integer primal–dual certificate. Sorted matching, cumulative-count integration and dense assignment agree on every unrestricted minimum. Only aggregate data and a digest of plotted coordinates are supplied. [Independent implementation](./verify_example.py) · [Verification receipt](./example-verification.json)

The remaining 23 experiments contribute their published summaries to the [24-person lower bound](./README.md). Their time-resolved percentage of disagreement has not been established. This example measures agreement under reassignment of retained plotted readings. It cannot separate physiological lag, calibration and sensor error.

## Replay

Use the university article linked above, with SHA-256 `f8c56d4124621674bef4562874df2fa504e158f17d61f904d5a24ac934c03125`. The two programs ran with Python 3.12, NumPy 2.3.5, SciPy 1.17.0, PyMuPDF 1.26.6 and Poppler 25.03.0. They reuse the entry's existing chronological matching, independent dynamic program and finite-window assignment code. [Python dependency pins](../damiano-2013/requirements.txt)

```sh
python example.py article.pdf > example-replay.json
cmp example-replay.json example-results.json
python verify_example.py article.pdf example-replay.json > example-verification-replay.json
cmp example-verification-replay.json example-verification.json
```

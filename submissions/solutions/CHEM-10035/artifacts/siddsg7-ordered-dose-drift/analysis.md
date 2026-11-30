# A dose-order reversal in a calibrated gas sensor archive

In two batches of the same metal-oxide sensor array, nominal 100 and 150 ppmv acetaldehyde switch order on one normalized resistance feature. For these data the change forces a fixed univariate monotone concentration decoder of that feature to have at least 20% relative error on one of the four group medians. The same obstruction applies when the decoder is told the analyte is acetaldehyde. [UCI archive and feature documentation](https://doi.org/10.24432/C5MK6M) · [Acquisition methods and nominal concentration table](https://pmc.ncbi.nlm.nih.gov/articles/PMC4510048/)

## The matched observations

The archive has 13,910 observations in ten chronological batches from the same array, covering six analytes. I grouped rows by batch, gas label and exact recorded concentration. For every pair of batches and every gas, I compared all pairs of doses that appear in both batches. Each of the four batch–dose groups had at least ten observations in the main comparison. Each of the 16 sensor channels supplies a raw and normalized steady-state resistance-change feature. Quantiles use the observed value at rank `ceil(p n)` in ascending order. A central-50% reversal requires the two dose groups' intervals between the 25th and 75th percentiles to be strictly ordered within each batch, with opposite orders across batches. The central-90% test uses the 5th and 95th percentiles. [Vergara et al., original drift study](https://doi.org/10.1016/j.snb.2012.01.074) · [Rodríguez-Luján et al., calibration study](https://doi.org/10.1016/j.chemolab.2013.10.012)

| Batches included, minimum 10 observations per cell | Comparisons per feature family | Raw median flips | Normalized median flips | Raw central-50% flips | Normalized central-50% flips | Normalized central-90% flips |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| All ten | 7,728 | 169 | 466 | 5 | 63 | 11 |
| Excluding batch 7 | 4,192 | 105 | 162 | 5 | 4 | 0 |

The acquisition paper flags some unexpectedly low concentration records, mainly in batch 7. The counts above use the archived labels, and the exclusion gives a sensitivity check. The count advantage for raw features at the median persists with the exclusion. At the central-50% threshold the advantage disappears. The strongest central-90% reversals involve batch 7. Each comparison reuses cells and the 16 channels share the exposure, so the counts describe this archive and do not represent independent replicates. [Acquisition paper, notes around Tables 1 and 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC4510048/#s0010)

## Acetaldehyde and a sharp error bound

The normalized feature on the second channel is archive column 10. Its order flips between batches 2 and 3, with strictly disjoint central intervals inside each batch.

| Batch | Dose (ppmv) | Observations | 25th percentile | Median | 75th percentile |
| --- | ---: | ---: | ---: | ---: | ---: |
| 2 | 100 | 21 | 8.978204 | 8.988788 | 9.010526 |
| 2 | 150 | 21 | 9.160604 | 9.190945 | 9.253239 |
| 3 | 100 | 24 | 9.187653 | 9.213900 | 9.357871 |
| 3 | 150 | 24 | 9.032503 | 9.055356 | 9.072665 |

Let the true doses be `l < h`. To have relative error strictly below `e` on both doses, their predictions must lie in the open intervals `(l(1-e),l(1+e))` and `(h(1-e),h(1+e))`. If `e <= (h-l)/(h+l)`, every prediction in the high-dose interval exceeds every prediction in the low-dose interval. An increasing decoder cannot supply those predictions for a reversed pair of inputs. A decreasing decoder meets the same obstruction in the batch with the opposite input order. The median inputs in the table therefore force maximum relative error of at least `(150-100)/(150+100) = 20%` for either monotone direction. The constant prediction 120 ppmv attains that bound on these two doses. Because the central intervals are disjoint in the obstructing batch, at least 11 of 21 readings in one dose group of batch 2 or at least 13 of 24 readings in one dose group of batch 3 must have relative error of at least 20%, depending on the decoder's direction.

The same normalized channel reverses its central-90% ordering for acetone at 150 and 200 ppmv between batches 2 and 7. A raw feature also reverses its central-50% ordering for acetone at 125 and 150 ppmv between batches 3 and 6. The exact percentiles for these controls are in `results.json`. These results constrain single-channel monotone calibrations. The array also supplies other sensor channels and transient responses, whose joint prediction accuracy is outside the scope of this check.

A calibration transfer benchmark can test this failure by fixing the train and evaluation batches before fitting, requiring identical analyte and nominal-dose cells on both sides, and reporting held-out dose ordering alongside prediction error. The earlier CHEM-10035 audit treats ionic strength, temperature and calibration definitions. This check isolates chronological transfer on the documented gas archive. [Earlier catalog audit](https://github.com/Okidoki9903/unsolved-science/pull/845)

## Replay

Download [the versioned-by-hash UCI zip](https://archive.ics.uci.edu/static/public/270/gas+sensor+array+drift+dataset+at+different+concentrations.zip). Run `python3.12 replay.py /path/to/archive.zip > replayed.json` and compare with `results.json`. The script checks the archive hash and uses exact decimal ordering. The raw archive stays with UCI. I also re-extracted the three witness profiles independently by matching the raw ASCII label and feature number and sorting rational values.

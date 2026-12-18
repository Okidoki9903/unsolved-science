# Three commercial glucose monitors in six adults

The Abbott FreeStyle Navigator, Dexcom Seven Plus and Medtronic Guardian were worn simultaneously during two inpatient visits per adult. At the prespecified two-minute matching tolerance, nine visits from five adults contained observations for all three device comparisons. On these 11,371 pair observations the mean absolute difference was **32.44 mg/dL**. Reassigning the same values in the best possible order within each visit and device pair left **21.79 mg/dL, or 67.15%**. Each visit and each device comparison received equal weight. Three visits had no Seven Plus–Guardian pairs within two minutes. The two-minute result for all twelve complete visits is therefore unavailable. At 150 seconds all twelve visits from all six adults contributed all three comparisons, and **67.63%** remained. [Primary study](https://doi.org/10.2337/dc12-0070) · [Author-hosted paper and twelve supplementary figures](https://sites.bu.edu/bionicpancreas/files/2014/07/DamianoCGM2013.pdf) · [Protocol committed before extraction](https://github.com/RickyDash/unsolved-science/commit/07fcc2d6c35291ade81d0892c5d1aeea785c81fd)

A further fixed-support analysis allowed only nearby reassignments. Requiring every reassigned pair to remain within 15 minutes left 99.64% of the primary disagreement. The median horizon required to attain the unrestricted floor was 19.85 hours across 27 visit–pair comparisons. [Certified time-restricted bounds](./displacement.md)

## Coverage and timing

| Maximum time gap | Visits with all comparisons | Pair observations in complete visits | Original mean absolute difference (mg/dL) | Minimum (mg/dL) | Retained |
|---|---:|---:|---:|---:|---:|
| 60 seconds | 2 of 12 | 2,269 | 27.70 | 19.83 | 71.58% |
| 120 seconds | 9 of 12 | 11,371 | 32.44 | 21.79 | 67.15% |
| 150 seconds | 12 of 12 | 17,130 | 32.30 | 21.85 | 67.63% |
| 300 seconds | 12 of 12 | 17,292 | 32.29 | 21.82 | 67.57% |

The primary complete visits were supplementary Figures 1–4 and 6–10. The smallest included visit–pair comparison had 11 observations. Allowing each available two-minute comparison to contribute, including those from incomplete visits, gives 33 of 36 visit–pair comparisons, 14,289 pair observations and 69.91% retained. Observations are counted separately when a monitor contributes to two comparisons. The source paper reports missing readings, particularly for the Seven Plus. [Study and supplement](https://sites.bu.edu/bionicpancreas/files/2014/07/DamianoCGM2013.pdf) · [Per-visit results](./results.json)

| Devices at 120 seconds, across available visits | Visits | Pair observations | Original (mg/dL) | Minimum (mg/dL) | Retained |
|---|---:|---:|---:|---:|---:|
| Navigator and Guardian | 12 | 6,035 | 27.57 | 18.77 | 68.10% |
| Navigator and Seven Plus | 12 | 4,712 | 34.31 | 28.48 | 82.99% |
| Seven Plus and Guardian | 9 | 3,542 | 36.87 | 20.45 | 55.47% |

The published subject labels explicitly connect each person's two visits. As a supplementary weighting check, giving the five represented adults equal weight produced 66.78% at two minutes. Leaving out each of them in turn gave 62.89–68.80%. Weighting the 11,371 individual pair observations equally gave 64.84%. At 150 seconds all six adults contributed both visits. These are descriptive comparisons for a small inpatient cohort. [Independent checks](./verification.json)

## Reading the published figures

Pages 11–22 of the authors' combined PDF contain an individual vector mark for each plotted reading. We extracted black circles for Navigator, blue plus signs for Seven Plus and green squares for Guardian. The red blood-reference marks, connecting lines, legend swatches, meal markers and exercise symbols are excluded. The supplement uses a shared 48-hour clock axis for the three separately positioned streams. The PDF preserves relative positions at about **12.95 seconds per horizontal increment**. It supplies no acquisition timestamps at higher precision or absolute dates. [Supplementary figures and device calibration](https://sites.bu.edu/bionicpancreas/files/2014/07/DamianoCGM2013.pdf)

The 49 hourly ticks span 13,344 coordinate increments. We checked the 17 printed three-hour labels and five labeled glucose levels on each page. Across all 19,010 wearable marks the largest residual from the horizontal coordinate grid was 0.010 increment, and the largest residual from a whole mg/dL value was 0.102 mg/dL. All 36 reconstructed minima and maxima matched the printed legend ranges. All 36 stream means were within 0.50 mg/dL of the printed means. No device/time coordinate was duplicated. Two independent PDF engines recovered the same figure, time-grid and integer-glucose triples for every reading.

The plots contain 6,895 Navigator, 5,276 Seven Plus and 6,839 Guardian marks. The legend counts sum to 18,994, sixteen fewer than the plotted marks. Twenty-three stream counts match exactly, ten differ by one, and three differ by two. Thirty-one plotted marks fall just outside the two labeled endpoints, within the displayed chart borders. We retained the plotted series in the primary test. Restricting both device times to the labeled 48-hour interval yielded 11,352 complete-visit pairs and 67.14% retained. The original export would be needed to resolve the authors' precise endpoint rule. [Extraction and legend audit](./results.json)

## Calculation and verification

Matching uses time alone. Among chronological one-to-one matchings within the stated tolerance, we maximize count, minimize total time gap, then take the lexicographically first tied sequence. On the selected values, the sharp minimum sum of absolute differences comes from pairing the two sorted lists, since uncrossing any reversed assignment cannot increase the cost. Each fraction in the tables divides the weighted minimum cost by the weighted original cost on identical support. This permits arbitrary within-visit permutations, including orders that a physical time delay cannot produce. It yields a lower bound for any correction restricted to reassigning the same retained values. It makes no assumption about which sensor is closer to blood.

Every primary timing optimum was unique. Varying the admissible time gap by one plot increment on either side of the primary cutoff gave 63.60% across five complete visits and 65.79% across ten. These are sensitivity analyses with different coverage. Using unrounded glucose coordinates on the original primary pairs gave 67.152% versus 67.154% after rounding. At 150 and 300 seconds two visit–pair comparisons had tied time-optimal matchings. Exhausting every combination of those optima gave respective ranges of 67.633–67.636% and 67.564–67.605%. [All scenarios](./results.json) · [Tie enumeration](./verification.json)

The primary parser uses MuPDF paths. A separate parser renders each original PDF page with Poppler, reads paths in the SVG, uses each blue plus's vertical stroke, and calibrates the glucose axis from the long gridlines. A suffix dynamic program independently selected the time matches. Cumulative-distribution integration reproduced all 252 visit–pair scenario sums. A general minimum-cost assignment solver checked all 33 nonempty primary comparisons. Only aggregate outputs and reproducible code are distributed here.

The experiment used three physical commercial devices. The protocol calibrated them using shared venous plasma measurements, including extra calibrations on specified occasions. One sensor informed closed-loop treatment during the experiments. The outcome concerns between-device disagreement in those conditions. It cannot apportion clinical error between devices, estimate a physiological lag, characterize the raw clock precision or establish a population percentage. [Primary methods](https://doi.org/10.2337/dc12-0070)

## Reproduce

Run from this directory with Python 3.12.14 and Poppler 25.03.0 on the executable path. Two downloads of the source PDF had SHA-256 `062a1c4138212e51304e4bf706c27c6e0e426b85d5f00818b1a97e7ca641c9fa`. Both programs check it. The main program reuses the adjacent Nightscout artifact's chronological matching code. [Pinned Python requirements](./requirements.txt) · [Analysis](./analyze.py) · [Independent verifier](./verify.py)

```sh
python -m pip install -r requirements.txt
curl -fLsS 'https://sites.bu.edu/bionicpancreas/files/2014/07/DamianoCGM2013.pdf' -o paper.pdf
python analyze.py paper.pdf > replay.json
cmp results.json replay.json
python verify.py paper.pdf replay.json > checked.json
cmp verification.json checked.json
```

# How much of the CHARM ring–CGM gap survives retiming?

Across **234 paired readings from two people**, the CHARM ring and a commercial continuous glucose monitor differed by **17.79 mg/dL** on average when matched by the published clock. The smallest possible gap was **17.65 mg/dL** if each new match had to stay within 15 minutes and **10.07 mg/dL** if it could move anywhere in its own session. Those are **99.21%** and **56.60%** of the synchronous gap. The two participants contribute equally, with equal weight for each of a participant's sessions. [Exact results](results.json) · [Saha et al., original study](https://doi.org/10.1038/s41467-026-75980-z)

| Participant represented in the figures | Sessions | Paired readings | Same time, mg/dL | Best within 15 min, mg/dL | Best anywhere in session, mg/dL |
|---|---:|---:|---:|---:|---:|
| Participant with type 1 diabetes, Fig. 5 | 4 | 144 | 27.15 | 26.87 (98.96%) | 15.48 (57.03%) |
| Healthy participant, Fig. 6a | 3 | 90 | 8.44 | 8.44 (100%) | 4.66 (55.22%) |
| Equal-participant mean | 7 | 234 | 17.79 | 17.65 (99.21%) | 10.07 (56.60%) |

The restricted result depends on how often the authors reported both readings. Only the two runs in Fig. 5a had any alternative 15-minute matches, covering 86 paired observations. The remaining five runs had at least 20 minutes between consecutive pairs. Five- and ten-minute windows permitted only the original matches in every run. The least allowable displacement that attained the unrestricted minimum in each run ranged from **300 to 590 minutes**. The optimizations allow a different shift for every reading, so their gains are upper bounds on what a single clock adjustment could achieve on the same observations. [Window-by-window costs](results.json)

## Published observations

Saha and colleagues measured sweat with an experimental ring and used person-specific calibration to estimate glucose on a blood concentration scale. The calibration uses fasting blood glucose and a measured change following a stimulus. The figure captions list fixed glucose coefficients for each person's displayed runs. The commercial CGM measures interstitial glucose. The Methods name Dexcom Stelo for the healthy participant and describe the other participant's comparator as a commercial CGM. The independent finger-stick values have their own column. The study's 420-point finger-stick comparison in Fig. 6b answers a different question. [Study, measurement methods and Figs. 5–6](https://pmc.ncbi.nlm.nih.gov/articles/PMC13507133/)

The publisher's Source Data workbook supplies an Excel time of day, a ring value and, on some rows, a CGM value. Times use the `h:mm` display format. Excel stores those clock times as fractions of a **day**. Native device clocks, calendar dates and acquisition offsets are unavailable in these panels. All numeric pairs on a common published row enter the primary analysis. The 229 additional rows with only ring glucose do not supply a comparison. Each of the seven panels has distinct triples of time, ring value and CGM value. [Source Data workbook, 40,334,872 bytes](https://static-content.springer.com/esm/art%3A10.1038%2Fs41467-026-75980-z/MediaObjects/41467_2026_75980_MOESM7_ESM.xlsx)

| Workbook sheet and panel | Columns for time, ring, CGM | Pairs | Paired times, first–last | Least window attaining unrestricted minimum |
|---|---|---:|---|---:|
| Fig. 5, a i | A, B, D | 43 | 11:15–22:00 | 525 min |
| Fig. 5, a ii | H, I, K | 43 | 11:15–22:00 | 375 min |
| Fig. 5, b | O, P, R | 26 | 09:45–22:30 | 300 min |
| Fig. 5, c | Z, AA, AC | 32 | 09:30–20:00 | 360 min |
| Fig. 6, a i | A, B, D | 32 | 09:30–20:00 | 590 min |
| Fig. 6, a ii | L, M, O | 32 | 09:30–20:00 | 390 min |
| Fig. 6, a iii | W, X, Z | 26 | 09:45–22:30 | 450 min |

## An unusual value in Fig. 5b

Cell R16 contains **6 mg/dL** for the CGM at 13:00. The printed panel supplies no legible replacement at that time. The result above uses the published value. Omitting that pair leaves **99.19%** within 15 minutes and **55.68%** with unrestricted reassignment. Allowing that cell to take *any* value from 40 through 400 mg/dL yields sharp ranges of **99.19–99.25%** and **55.37–58.77%**, respectively. The range is a sensitivity assumption. The true value of that point is unknown. [Publisher's figure](https://www.nature.com/articles/s41467-026-75980-z/figures/5)

To bound all replacements, hold the other 233 pairs fixed. The synchronous cost of the affected session is affine between breakpoints at ring values. Its 15-minute graph admits only identical-time pairs. For the unrestricted cost, the replacement's sorted rank can change only at another CGM value, and the sign of its absolute gap can change at a ring value. Between consecutive breakpoints the overall residual fraction is a ratio of affine functions with a positive denominator. It is monotone or constant there, so the two band endpoints and all interior breakpoints suffice. There were 42 candidate points.

## Calculation and interpretation

Every assignment uses every retained ring value and every retained CGM value exactly once within the same session. The objective is the mean absolute paired difference. Sorting both columns gives the unrestricted optimum. At a finite window, the code solves a minimum-weight bipartite assignment on clock-admissible pairs and checks an integer dual certificate. Relative results divide the resulting aggregate mean by the aggregate synchronous mean. They are descriptive for these two people. Repeated runs do not provide independent participants for population inference, and the authors' personal calibration and common published clock limit interpretation as a clinical accuracy or sensor-lag study. [Analysis](analyze.py) · [Independent replay](verify.py)

The independent replay reads the workbook's underlying XML, converts its day fractions to clock minutes, and checks every finite-window result with a dense assignment solver. It obtains the unrestricted result by integrating the absolute difference in marginal counts, and verifies each least window against the preceding minute. The raw XML differs from whole-minute times by at most 7.04 × 10⁻¹⁴ minutes and from the glucose grid of 0.00001 mg/dL by at most 10⁻¹⁴ mg/dL. That grid preserves the authors' published digits. It does not describe the sensors' measurement precision.

## Reproduce

Run these commands in this directory with Python 3.12. The workbook is published with the paper. The two programs check its SHA-256 before reading it. The repository contains aggregate results and analysis code.

```sh
python -m pip install -r requirements.txt
curl --fail --location --output source.xlsx 'https://static-content.springer.com/esm/art%3A10.1038%2Fs41467-026-75980-z/MediaObjects/41467_2026_75980_MOESM7_ESM.xlsx'
python analyze.py source.xlsx > replay.json
cmp results.json replay.json
python verify.py source.xlsx replay.json
```

Source Data SHA-256 `c3fb19aed296d3515055f18efe2aff54d2d3f3eb7fa0a0636bb248e5bb9f55e0`.

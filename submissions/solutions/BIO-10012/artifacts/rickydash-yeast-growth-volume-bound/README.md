# How much does growth rate tell us about yeast division size?

Across 25 cultures of fission yeast, **any rule that predicts equal or larger division volumes at higher growth rates must miss at least one culture mean by 59.0 µm³**. The sharp multiplicative error is a factor of **1.660**. These limits follow from 1,242 published single-cell measurements. Bertaux and colleagues had already shown that different ways of slowing growth produce different size responses. This analysis puts an exact bound on what a single monotone growth law can explain. [Original study](https://doi.org/10.17912/micropub.biology.000833) · [Versioned data](https://doi.org/10.5281/zenodo.7870787)

Two cultures force the bound. Cells under translation inhibition divided at a mean volume of **185.2 µm³** at a growth rate of **0.142 per hour** (14 cells). An ammonium-limited culture grew faster, at **0.159 per hour**, while dividing at **67.2 µm³** (70 cells). Even the best possible nondecreasing rule cannot follow that drop. In the 13 cultures limited to glucose or ammonium titration and their shared base medium, the best achievable factor was **1.046**, with an absolute error of **3.52 µm³**.

![Measured population growth rate and single-culture mean division volume](division-volume.png)

| Conditions included | Cultures | Smallest possible worst-case factor | Smallest possible worst-case error in µm³ |
|---|---:|---:|---:|
| All measured conditions | 25 | 1.660 | 59.00 |
| Glucose and ammonium titration plus base | 13 | 1.046 | 3.52 |
| Nitrogen source plus base | 7 | 1.285 | 25.38 |
| Translation inhibition plus base | 7 | 1.364 | 42.85 |

The factor and the absolute error use different definitions of distance and may have different best-fitting curves. A factor of 1.660 allows overprediction by multiplication by 1.660 or underprediction by division by 1.660.

## Why the bound is sharp

Write yᵢ for a measured culture mean. Among all ordered pairs in which culture i grows no faster than culture j, let R be the largest ratio yᵢ/yⱼ, including a self-pair so R is at least one. If a nondecreasing predictor fits every point within factor F, the slower culture needs a prediction of at least yᵢ/F, and the faster culture can accept at most F yⱼ. Together these require F ≥ √R.

This bound is attained. At each observed growth rate, take the largest mean seen at that or any lower rate and divide it by √R. The resulting predictions are nondecreasing and fit every mean within √R. The corresponding sharp additive error is half the largest downward difference. The code verifies the multiplicative construction with exact fractions and solves 18 log-scale optimization problems independently.

## How stable is the comparison?

Selecting the limiting pair on half the cells from each culture and then measuring that pair on the other halves gave **174.7 versus 67.0 µm³**, still forcing a factor of **1.615**. These cells share their parent cultures. When the true growth rate for every culture is allowed to vary by ±0.020 per hour, the pairs whose order stays certain still force a factor of at least **1.542**.

These are bounds on the measured culture means. The data identify septating cells from microscopy and provide no replicate-culture identifiers for estimating between-culture sampling uncertainty. Growth rate assays also differed between some treatment families. Fitting the 13 nutrient-titration cultures closely describes their internal order and does not measure predictive accuracy on a new culture. Molecular mechanisms and other environments remain open questions.

## Reproduce the result

The original source CSVs are bundled with attribution to Bertaux, Kleijn, Marguerat and Shahrezaei under CC BY 4.0. Run from this folder with Python 3.11. The program verifies both source hashes. It writes every culture mean, an attaining predictor, the entire series of growth-rate sensitivity checks, and the held-out cell comparison. [Source repository at the analyzed revision](https://github.com/istvankleijn/pombesize/tree/edf112521f9f06bb002e60a861483ec4bf431746) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

```sh
python -m pip install -r requirements.txt
python analyze.py source replay
```

The [local analysis specification](protocol.md) was fixed before computing culture means. This is an empirical and mathematical contribution to the catalog question BIO-10012.

# How accurately does shell appearance predict egg temperature?

In a separate cohort of 44 chicken eggs, a model using mass and shell brightness predicted the eggs' temperatures relative to white eggs with a root-mean-square error (RMSE) of **0.574°C**. Mass alone gave **1.433°C**, and shell colour class alone gave **0.719°C**. The estimated benefit of adding continuous brightness and mass over using colour class alone was 0.145°C, with a conditional 95% interval of **−0.098 to +0.345°C**. These estimates come from a reanalysis of the original measurements of Wisocki, Kennelly, Rojas Rivera, Cassey, Burkey and Hanley. [Primary study](https://doi.org/10.1038/s41559-019-1003-2) · [Original measurements, CC BY 4.0](https://doi.org/10.6084/m9.figshare.9745109.v1)

![Sun and dark-room measurements, prediction on held-out eggs, and shell versus interior temperatures](thermal_benchmark.png)

## Paired training and held-out observations

The same 48 chicken eggs were measured in sunlight after starting at incubation temperature and in a dark room. Subtracting each egg's dark-room reading from its sunlight reading produced one paired training value per egg. Mass and brightness used the authors' standardized units. Adjusted for mass, the brightness coefficient was −1.241°C per standardized unit in sunlight and +0.042°C in the dark room. The paired difference in coefficients was **−1.283°C** (conditional 95% interval −1.515 to −1.064).

The model was then frozen and tested against 44 different eggs that began at ambient temperature before sun exposure. The outcome in each cohort was the study's temperature difference relative to white chicken eggs over the 25-minute assay, expressed in °C. The archive supplies an aggregated endpoint for each egg. [Original figure and endpoint definition](https://www.nature.com/articles/s41559-019-1003-2/figures/5)

| Frozen predictor | Held-out RMSE (°C) | Held-out mean absolute error (°C) |
| --- | ---: | ---: |
| Training mean | 1.483 | 1.329 |
| Mass | 1.433 | 1.222 |
| Colour class | 0.719 | 0.487 |
| Mass and brightness | 0.574 | 0.430 |
| Mass and colour class | 0.820 | 0.653 |
| Mass, colour class and brightness | 0.867 | 0.654 |

The 0.860°C RMSE improvement over mass alone had a 95% interval of 0.481 to 1.079°C. Intervals resample training and test eggs within colour class, refit the model and recalculate the white-egg reference within each sample. They describe variation within these archived cohorts. All paired training conditions for an egg stay together. The training-mean and class-only controls were added after inspecting the initial fits. Within colour class, the extra contribution from brightness remained uncertain.

In the same study, the chicken model gave an RMSE of 0.693°C in 11 duck eggs and 2.111°C in 11 quail eggs. It overpredicted the quail contrast by an average of 1.970°C. Both groups were outside the chicken training mass range. The study took place at one location.

## What the internal measurements add

A separate dataset contains paired shell-surface and internal temperatures for 24 chicken eggs. Six different eggs were sampled at each of four exposure times, with three brown and three white eggs at each time. Averaging the four time-specific brown–white contrasts gave **3.692°C at the shell surface** and **0.750°C inside**. The excess at the surface was **2.942°C** (conditional 95% interval 2.525 to 3.350°C). Colour-group differences in a shell measurement therefore cannot be applied directly to the egg interior. The individual egg identifiers and conditions in this separate assay do not provide an interior calibration for the 44 test eggs.

The measurements link shell appearance to a thermal phenotype under these study conditions. Exposure environment, breed and other shell traits can covary with the measured predictors. Reproductive benefit and the evolutionary origin of brightly coloured eggs remain open. The visibility, predation and causal-specification studies in the catalog address other aspects of that question. [Visibility analysis](https://github.com/Okidoki9903/unsolved-science/pull/2868) · [Predation analysis](https://github.com/Okidoki9903/unsolved-science/pull/3854)

## Reproduction

```sh
python -m pip install -r requirements.txt
python reproduce.py cache/wisocki.zip rerun
```

The entry point downloads the original 2.1 MB archive, verifies its published MD5 and the pinned SHA-256, and extracts three unchanged source members. It re-estimates all seven fitted models and the zero baseline. A standard-library audit parses the original workbook XML independently and checks 34 coefficients, 308 held-out predictions, the separate assay's contrasts, and 42 bootstrap quantile endpoints. Detailed results, all bootstrap draws, and the figure are written into the output directory. The supplied benchmark records independently reproduced values. [Original data release](https://doi.org/10.6084/m9.figshare.9745109.v1)

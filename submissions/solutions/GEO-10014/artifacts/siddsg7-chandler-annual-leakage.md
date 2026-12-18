# Annual leakage and the post-minimum Chandler harmonic

The Chandler wobble is a free mode with a period near 433 days. Excitation by air, water and the solid Earth can maintain or attenuate that mode. Properties controlling the free period and sources of excitation enter different terms of the equation of motion. The present benchmark isolates measurement of the 433-day component before physical attribution. It uses daily polar motion from IERS C04, including the 20u24 product through 31 October 2026. [Jeon et al., linearized Liouville equation and decomposition](https://doi.org/10.1029/2025GL116191), [Yamaguchi and Furuya, excitation and damping analysis](https://doi.org/10.1186/s40623-023-01944-y), [IERS C04 20u24 metadata](https://datacenter.iers.org/versionMetadata.php?filename=latestVersionMeta%2F254_EOP_C04_20u24.62-NOW254.txt).

## Measurement and a zero-Chandler control

The observable is `p=x−iy`, in milliarcseconds, with IERS `y` positive toward 90° west. The base model fits an offset, a linear trend, and both rotations of the 433-day harmonic to the daily complex series. The joint model adds both rotations of the annual and semiannual harmonics, with periods 365.25 and 182.625 days. The reported Chandler radius is the magnitude of the coefficient of the prograde 433-day term. The annual–Chandler beat period for these fixed frequencies is 6.39 years. [USNO polar-coordinate convention](https://maia.usno.navy.mil/information/what-is-eop).

In a daily four-calendar-year window, a pure prograde annual circle of radius 100 mas produces an apparent Chandler coefficient with radius 48.26 mas in the base fit. The joint fit recovers zero. For the observed series the omitted seasonal contribution can be reconstructed by projecting the fitted seasonal terms onto the base model. The base Chandler coefficient equals the joint Chandler coefficient plus this seasonal projection as complex numbers. The radius bias depends on relative phase.

## Observed four-year and recent windows

| IERS C04 20u24 window, calendar years inclusive | Base Chandler radius, mas | Joint Chandler radius, mas | Joint radius with linear annual envelope, mas |
| --- | ---: | ---: | ---: |
| 2001–2004 | 185.94 | 148.02 | 128.75 |
| 2005–2008 | 103.53 | 130.39 | 148.77 |
| 2009–2012 | 90.56 | 60.73 | 63.60 |
| 2013–2016 | 64.55 | 32.92 | 22.73 |
| 2017–2020 | 40.96 | 14.06 | 7.33 |
| 2021–2024 | 108.42 | 64.78 | 84.40 |

The four-year joint fits reproduce a low Chandler coefficient in 2017–2020 and a larger coefficient in 2021–2024. The result persists when the annual model can vary linearly within a window. Repeating the fixed-window joint fits on the earlier C04 20 product changes the Chandler radii by at most 0.0022 mas. Both products use overlapping observations. This is a product revision check. [IERS C04 20 metadata](https://datacenter.iers.org/versionMetadata.php?filename=latestVersionMeta%2F234_EOP_C04_20.62-NOW234.txt).

Across the three- to six-year windows ending 31 October 2026, constant-annual joint radii range from 55.59 to 72.01 mas. The four-year window starting 1 November 2022 gives 68.53 mas, or 71.78 mas with a drifting annual envelope. The three-year estimate falls from 72.01 to 30.30 mas when annual drift is added. In the four-year recent window, shifting the trial Chandler period from 430 to 434 days gives constant-annual estimates from 68.11 to 69.88 mas. The estimates describe coefficients of local harmonic fits. Short-window separation is sensitive to the annual model, even when sensitivity to this trial period range is modest.

An attribution test should use a Chandler estimate that resolves seasonal motion and a separately constrained excitation model. In the linearized Liouville equation, the forcing inferred from a measured trajectory `p(t)` is `p(t)+(i/σ)dp/dt` for whichever complex free frequency `σ` is used. Polar motion alone therefore permits a different inferred forcing for each choice of `σ`. Independent excitation and interior constraints are needed to distinguish those fits. The coefficients here measure the signal for the stated filters and do not determine damping, a mantle profile or the source of excitation. [Linearized dynamics](https://doi.org/10.1029/2025GL116191), [earlier catalogue reduction](https://github.com/Okidoki9903/unsolved-science/blob/6a5cde34f0385f11950df97b248020067cdaca9d/submissions/solutions/GEO-10014/0jz-reduction-chandler-wobble-to-mantle-rheology.json).

## Reproduction

Run `python3.10 siddsg7-chandler-annual-leakage.py` or use a newer Python interpreter. The frozen input contains the two IERS products from 1 January 2001 through the latest date available in each downloaded CSV. The script validates the calendar and Modified Julian Dates. It checks the complex projection identity, residual orthogonality and recovery in the annual-only control. An independent normal-equation calculation reproduced the 32 constant and drifting annual fits to within 0.000001 mas after output rounding. Raw IERS CSVs are listed in the result JSON. To rebuild the input, save the files as `iers-20u24.csv` and `iers-20.csv` and pass their folder with `--input-directory`.

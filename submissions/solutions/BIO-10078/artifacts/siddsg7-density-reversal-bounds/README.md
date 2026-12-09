# Density changes reverse more often when they share a census year

In TetraDENSITY v2.6, 7,420 four-year windows from 184 source references can be assembled by matching species, site, method, units, and available protocol labels. Two consecutive annual changes reverse direction **4.69 to 13.46 percentage points more often** than the first and last annual changes in the same four-year window, with equal weight per source reference. These are sharp bounds over every possible selection of one recorded density per year in each series. A selected value is used consistently across overlapping windows.

The excess remains positive when dropping any one reference, with an overall range of 4.17 to 13.81 points. It also remains positive with equal weight per window, at 3.27 to 18.77 points. If the match pools different sampling areas, seasons, and detailed method annotations, the sharp range is −7.32 to +30.53 points under equal reference weighting. Protocol labels matter for the direction of this comparison when several annual values are available.

| Matching and annual-value rule | Four-year windows | References | Extra reversals in adjacent changes, equal reference weight |
|---|---:|---:|---:|
| Protocol fields matched, single-valued years only | 6,480 | 174 | 9.03 percentage points |
| Protocol fields matched, any recorded value | 7,420 | 184 | 4.69 to 13.46 points |
| Basic matching, single-valued years only | 3,800 | 164 | 10.56 points |
| Basic matching, any recorded value | 5,661 | 215 | −7.32 to 30.53 points |

A density increase followed by a decline, or a decline followed by an increase, counts as a reversal. A flat change counts as zero. In a sequence of four distinct census years, average the reversal indicators for the two adjacent change pairs and subtract the reversal indicator for the first-versus-last change pair. Averaging within each paper and then across papers gives the reported excess. A secondary score gives repeated direction a value of −1, reversals +1, and ties zero. Its protocol-matched bound is +9.00 to +26.33 points.

## Matching and exact bounds

Use native records with positive finite density and a single four-digit survey year. The basic series key holds the reference, reported and standardized species and subspecies, site name and coordinates, country, method and submethod, and density units fixed. Protocol matching adds sampling area and units, season and the detailed method note. Fields that are missing match other missing values on that field. Multiple equal values in one year count once. Runs break at missing years, and the single-valued analysis also breaks at years with more than one distinct value. The archive contributes 3,988 bird, 3,266 mammal, 163 reptile and 3 amphibian windows under detailed matching and unrestricted annual choices. Some windows overlap or come from the same site or publication.

For each consecutive run, choose a density for the next year and compute the sign of the new change. The last selected density and two previous signs determine the next four-year score. Keeping the minimum and maximum for each such state computes exact bounds by induction. Summing the run optima is valid because no choice is shared across series or runs. The same reversed-run recurrence checks every optimum in the other temporal direction. Direct Cartesian enumeration checks 1,812 of the 1,825 protocol-matched runs under all recorded choices and all 1,517 runs in the single-valued sample. The reference and pooled means are exact rationals.

Freckleton and colleagues show how measurement error can introduce negative serial dependence in observed changes when adjacent changes use a shared census value. A positive excess here also compares two different temporal separations. Biological feedback, changing observation conditions, and differences in how long density changes persist can all contribute. This census gives a sharp descriptive comparison under the archive keys and does not estimate the fraction due to measurement error or test density regulation by itself. [TetraDENSITY 2.0](https://doi.org/10.1111/geb.13929) · [Census error and density dependence](https://doi.org/10.1111/j.1365-2656.2006.01121.x)

## Replay

Run `python3 verify.py` with Python 3.12 or newer. It retrieves and hashes the [pinned version 2.6 CSV](https://github.com/andrewzamp/TetraDENSITY/tree/cfa9c059009ca5433d863b1a74d67bd1db1c047d/data), or accepts an already downloaded copy with `--csv`. This artifact includes only aggregate results and code.

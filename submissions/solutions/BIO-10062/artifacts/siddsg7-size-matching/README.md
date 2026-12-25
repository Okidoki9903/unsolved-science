# Size-matched opening counts in Aleutian Paleodictyon

The published Aleutian Trench survey classified photographs by the geometry
of their central openings. Its pooled analysis also found a difference in
visible opening counts and in the ratio of openings to mesh size. The
supplement supplies 437 distinct image IDs from stations 4, 8, 12 and 14,
with 248 central-hexagonal (PM1) and 189 irregular (PM2) traces. The survey's
mesh size is the mean of the longest and shortest spans of the whole trace.
[Miguez-Salas et al. (2023)](https://doi.org/10.1038/s41598-023-34050-w)

Match traces one-to-one across the two morphotypes, within station, allowing
the larger measured span to be at most 1.025, 1.05 or 1.10 times the smaller.
At each station use the largest feasible number of pairs. The intervals
below span all such maximum-cardinality matches, including matches chosen
to make the finding as weak as possible. Each endpoint can use a different
set of pairs. Mean opening counts are rounded to three decimal places.

| Largest span ratio | Pairs | Mean PM1 minus PM2 openings | Pairs with more PM1 openings | Pairs with larger PM1 area proxy | Pairs with larger PM1 area proxy under ±5% independent span error |
|---:|---:|---:|---:|---:|---:|
| 1.025 | 142 | 0.944 to 4.092 | 47 to 136 | 53 to 137 | 13 to 91 |
| 1.05 | 147 | 1.027 to 4.224 | 47 to 145 | 50 to 145 | 13 to 110 |
| 1.10 | 147 | 0.714 to 4.415 | 32 to 146 | 38 to 147 | 7 to 117 |

The pooled average difference is positive at each tolerance. At 5% the
matching covers all traces of the locally less common type at each
station and 294 of 437 traces overall. Station-level total count contrasts
are −39 to 148, 45 to 60, 163 to 319 and −18 to 94, respectively. Stations
8 and 12 have positive station-level contrasts at all three tolerances.
The remaining stations allow either sign. Removing station 12 lets the
minimum pooled total at 5% fall to −12 openings across 50 pairs.

The area proxy is O/S², where O is visible openings and S is the survey's
mesh size in cm. It uses the quadratic scaling of area with size for
geometrically similar shapes. Individual area and shape factors were not
measured. The intervals for the mean PM1 minus PM2 area proxy are
[0.1640, 1.2901], [0.1538, 1.3755] and [0.0677, 1.5108] in openings per
squared cm of span, in the same tolerance order and rounded outward.
The error column counts pairs whose comparison stays strictly
positive for independent span perturbations of up to 5% in either trace.
Pair membership and opening counts stay fixed for this sensitivity
calculation. The possible pairwise fractions in the table span one-half.
A positive average thus carries no guarantee of a majority across
admissible matches.

## Certificate

A bipartite graph connects eligible PM1 and PM2 traces. For each integer
score g and each station, maximize P − g for the lower endpoint and P + g
for the upper endpoint. Set P = 2M min(n₁,n₂) + 1, where M is the largest
absolute score. This makes one extra pair worth more than the largest
possible total score difference. Each endpoint supplies a disjoint
matching and nonnegative integer vertex potentials summing to its
weighted objective. For every eligible edge the sum of its two potentials
is at least its weight. Summing over any alternative disjoint matching
bounds its objective by the sum of all potentials. Equality certifies
optimality. Station pools have disjoint vertices, so endpoint sums are
simultaneously attainable. For the area proxy mean the verifier floors
each edge score in units of one millionth and brackets the unfloored
mean to within one millionth at each endpoint.

Run from this artifact directory with Python 3.10+ and SciPy.

```sh
curl -fL 'https://static-content.springer.com/esm/art%3A10.1038%2Fs41598-023-34050-w/MediaObjects/41598_2023_34050_MOESM1_ESM.csv' -o morphometry.csv
python verify.py morphometry.csv
```

The verifier pins the publisher CSV by SHA-256, computes eligibility with
exact rational arithmetic, and checks 120 integer optimum certificates.
Witness indices are zero-based in publisher CSV order within the
indicated station and morphotype. The default check uses the saved
witnesses and potentials. The optional `--write` mode regenerates both.

## Scope

These are finite-sample contrasts from visible openings in photographs.
The analysis gives a size- and station-constrained description and
quantifies its dependence on the choice of matched pairs. Detection,
local habitat, and the morphological classification itself may affect
the measured counts. The identity of the maker and whether these
morphotypes are distinct ichnospecies remain open.

The 2023 Aleutian study reports pooled morphometrics. Other comparative
work includes [Durden et al. on Clarion–Clipperton specimens](https://doi.org/10.1007/s12526-017-0636-0)
and [Wang's 2026 study of fossil cell geometry](https://doi.org/10.1016/j.earscirev.2026.105639).
These studies address related geometry. The delta here is the
certified range over all maximum-size within-station matches of
Aleutian specimens, together with the span-error sensitivity.

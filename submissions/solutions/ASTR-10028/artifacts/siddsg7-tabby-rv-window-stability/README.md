# How the SOPHIE zero point affects the ranking of Tabby’s Star period windows

All five period windows come from Table 1 of Madurga-Favieres et al.
([paper](https://doi.org/10.1093/mnras/stag1273),
[open manuscript](https://arxiv.org/abs/2607.20643)). The analysis uses the 43
reported SOPHIE measurements and errors in Table B1. Grouping by the integer
part of the reported BJD offset gives 29 nights. Two nights have multiple
reported exposures (10 and 6), giving 60 possible datasets with one
measurement per night. The early group has nine nights. The late group has
20 nights. Day 2,000 in the published BJD coordinate falls within the gap
between days 831 and 3,282, and partitions the observations into those groups.

At fixed jitter 212 m/s, with one fitted velocity zero point, the roughly
1,302-day window ranks first in all 60 nightly datasets. The result holds
for every period in each of the five reported windows and for the transit
epoch 1730.164 ± 0.004 days in BJD − 2457000. The smallest enclosed score
margin over another window is 0.1041 standard-error units. At the same
jitter with early and late zero points fitted independently, the center of
window 3 ranks first in 43 datasets and the centers of windows 4 and 5 rank
first in 9 and 8. The ordering holds continuously across all windows for 43,
8 and 8 of those selections, respectively. The interval bounds leave one
selection unresolved. At the window centers the score gap of window 4 over
window 5 ranges from +0.0982 to +0.5159 with a common zero point, and from
−0.1111 to +0.4060 with separate zero points.

The midpoint counts remain identical at fixed jitters 179 and 252 m/s, the
published endpoints of the reported jitter interval. With separate zero
points the counts for period-wide winners are 43, 7 and 7 at 179 m/s, and
43, 6 and 8 at 252 m/s. At 212 m/s the results also give the extrema after any
one night is dropped, evaluated at the window centers. Weighted nightly
means and all 43 individual exposures are reported separately.

## Calculation

For each phase-locked circular template, use
`x(t) = -sin(2π(t − τ)/P)`. Fit a signed amplitude and the chosen zero
points with weights `w_i = 1/(s_i² + j²)` from the reported velocity errors
and fixed jitter. Center the template and velocities by weighted means
within each zero-point group. With the centered vectors `X,Y` and
weighted inner product, let `N = <X,Y>_w` and `R = ||X||_w`. The amplitude
is `N/R²`, and the signed score, in conditional standard-error units, is
`N/R`. The verifier compares both weighted projections with the independent
formulas obtained by subtracting products of groupwise first moments from
uncentered second moments.

Partition each window into period cells at most 0.025 day wide and let
`h` be the cell half-width. For a window whose lower endpoint is `L` and
an epoch range with half-width `d = 0.004`, each template coordinate varies
from the cell midpoint by at most
`h · 2π(|t_i − τ| + d)/L² + d · 2π/L`. This follows by bounding both partial
derivatives. Calling this bound `b_i`, the numerator changes by at most
`sum(w_i |Y_i| b_i)`, and the weighted norm changes by at most
`sqrt(sum(w_i b_i²))` because weighted centering is an orthogonal projection.
Independent numerator and norm intervals enclose their ratio. The script
adds small outward floating-point margins and compares the enclosed scores
for cells within each original period window. A ranking is certified when
one lower endpoint is larger than every competing upper endpoint for that
same exposure selection. The interval method can leave a ranking unresolved.

## Data and interpretation

`rv.csv` transcribes only the time, velocity and uncertainty printed in
Table B1, in the table's units. Velocities and errors are in m/s. Its
SHA-256 is `1cd4a5447dcdf266674df2097f4c666851014564a1505cd3996a60e22c05f835`.
The public preprint PDF used for transcription had SHA-256
`bc4a0e637a54a5a1b96905a17dacfb196e17131b843b80f28f79eb9134b7e10f`.
Run `python3 verify.py` from the artifact directory to replay the results
using the Python standard library.

This sensitivity analysis conditions on the printed errors, a fixed jitter
and a transit phase. The paper fits an eccentric Keplerian model and uses
additional observations. The two-zero-point comparison measures sensitivity
to an early/late calibration choice. The data here do not estimate an
instrumental change independently of the template, establish a companion,
or provide a global detection significance. The printed period windows
are used as a fixed test set.

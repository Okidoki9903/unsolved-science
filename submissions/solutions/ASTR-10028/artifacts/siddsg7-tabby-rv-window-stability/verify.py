#!/usr/bin/env python3
"""Phase-locked fits to the printed SOPHIE table with period-interval bounds."""

import argparse
from collections import Counter, defaultdict
import csv
import hashlib
from itertools import product
import json
from math import ceil, fsum, isfinite, pi, sin, sqrt
from pathlib import Path

T0 = 1730.164
T0_RADIUS = 0.004
WINDOWS = ((1029.7, 1031.5), (1034.5, 1035.3), (1301.0, 1303.6),
           (1345.640, 1345.656), (1367.3, 1368.3))
SCHEDULE_CUT = 2000.0
JITTERS = (179.0, 212.0, 252.0)


def weighted_center(values, weights, groups):
    centered = list(values)
    for indices in groups:
        total = fsum(weights[i] for i in indices)
        mean = fsum(weights[i]*values[i] for i in indices) / total
        for i in indices:
            centered[i] -= mean
    return centered


def read_rows(path):
    with path.open(newline="") as stream:
        data = [tuple(float(row[k]) for k in ("time", "rv", "uncertainty"))
                for row in csv.DictReader(stream)]
    assert len(data) == 43 and data == sorted(data)
    assert all(isfinite(x) for row in data for x in row)
    return data


def setup(rows, jitter, split):
    times, y, errors = zip(*rows, strict=True)
    weights = tuple(1 / (error**2+jitter**2) for error in errors)
    n = len(times)
    groups = tuple(
        tuple(i for i in range(n) if (times[i] >= SCHEDULE_CUT) == later)
        for later in (False, True)
    ) if split else (tuple(range(n)),)
    assert all(groups)
    centered = weighted_center(y, weights, groups)
    return times, y, weights, groups, centered


def fit_from_design(model, period):
    time, values, w, groups, y = model
    basis = [-sin(2*pi*(t-T0)/period) for t in time]
    x = weighted_center(basis, w, groups)
    numerator = fsum(wi*xi*yi for wi,xi,yi in zip(w,x,y,strict=True))
    information = fsum(wi*xi**2 for wi,xi in zip(w,x,strict=True))
    # Independent GLS identity from weighted groupwise second moments.
    independent_n = fsum(
        fsum(w[i]*basis[i]*values[i] for i in indices)
        - fsum(w[i]*basis[i] for i in indices)*fsum(w[i]*values[i] for i in indices)
        / fsum(w[i] for i in indices)
        for indices in groups
    )
    independent_i = fsum(
        fsum(w[i]*basis[i]**2 for i in indices)
        - fsum(w[i]*basis[i] for i in indices)**2 / fsum(w[i] for i in indices)
        for indices in groups
    )
    assert abs(independent_n-numerator) < 1e-10
    assert abs(independent_i-information) < 1e-12
    return numerator, sqrt(information)


def nominal(model, period):
    n, root_i = fit_from_design(model, period)
    return n/root_i, n/root_i**2


def enclose(model, low, high):
    """Enclose fitted scores and amplitudes throughout a period/epoch rectangle."""
    time, _, weights, _, y = model
    edges = max(1, ceil((high-low)/0.025))
    step = (high-low)/edges
    half = step/2
    max_dx = [
        half*2*pi*(abs(t-T0)+T0_RADIUS)/low**2 + T0_RADIUS*2*pi/low
        for t in time
    ]
    n_radius = fsum(w*abs(v)*x for w,v,x in zip(weights,y,max_dx,strict=True)) + 1e-10
    i_radius = sqrt(fsum(w*x*x for w,x in zip(weights,max_dx,strict=True))) + 1e-12
    z_min, k_min = float("inf"), float("inf")
    z_max, k_max = -z_min, -k_min
    for i in range(edges):
        p = low+step*(i+0.5)
        n, direction_norm = fit_from_design(model,p)
        numerators = (n-n_radius, n+n_radius)
        denominators = (direction_norm-i_radius, direction_norm+i_radius)
        assert denominators[0] > 0
        z_corners = [x/y for x,y in product(numerators,denominators)]
        k_corners = [x/y**2 for x,y in product(numerators,denominators)]
        z_min, z_max = min(z_min,*z_corners), max(z_max,*z_corners)
        k_min, k_max = min(k_min,*k_corners), max(k_max,*k_corners)
    return [z_min-1e-9,z_max+1e-9], [k_min-1e-7,k_max+1e-7]


def aggregate_night(rows):
    times, velocities, errors = zip(*rows, strict=True)
    w = [1/e**2 for e in errors]
    total = fsum(w)
    return (
        fsum(t*v for t,v in zip(times,w,strict=True))/total,
        fsum(t*v for t,v in zip(velocities,w,strict=True))/total,
        1/sqrt(total),
    )


def summary(data):
    by_night = defaultdict(list)
    for row in data:
        by_night[int(row[0])].append(row)
    assert len(by_night) == 29 and sorted(map(len,by_night.values())) == [1]*27 + [6,10]
    night_options = tuple(by_night.values())
    alternative_panels = list(product(*night_options))
    mean_nights = [aggregate_night(records) for records in night_options]
    assert len(alternative_panels) == 60 and sum(row[0]<SCHEDULE_CUT for row in mean_nights) == 9
    midpoints = [(a+b)/2 for a,b in WINDOWS]
    outcomes = {}
    for jitter in JITTERS:
        structured = {}
        for split in (False, True):
            name = "separate_epoch_offsets" if split else "shared_offset"
            midpoint_scores = []
            bounded = []
            delete_one = []
            for rows in alternative_panels:
                model = setup(rows,jitter,split)
                midpoint_scores.append([nominal(model,p) for p in midpoints])
                bounded.append([enclose(model,low,high) for low,high in WINDOWS])
                if jitter == 212:
                    for i in range(len(rows)):
                        reduced = setup(rows[:i]+rows[i+1:],jitter,split)
                        delete_one.append([nominal(reduced,p)[0] for p in midpoints])
            midpoint_counts = Counter(max(range(5),key=lambda i: row[i][0])+1 for row in midpoint_scores)
            guaranteed_winners = Counter(
                i+1 for panel in bounded for i in range(5)
                if all(panel[i][0][0]>panel[j][0][1] for j in range(5) if j != i)
            )
            windows = {}
            for i in range(5):
                windows[str(i+1)] = {
                    "continuous_score_enclosure": [min(p[i][0][0] for p in bounded),
                                                    max(p[i][0][1] for p in bounded)],
                    "continuous_amplitude_enclosure": [min(p[i][1][0] for p in bounded),
                                                        max(p[i][1][1] for p in bounded)],
                    "score_range_when_any_one_night_dropped_at_midperiod":
                        [min(p[i] for p in delete_one), max(p[i] for p in delete_one)] if delete_one else None,
                }
            minimum_gaps_at_midpoints = [
                min(panel[2][0]-panel[i][0] for panel in midpoint_scores) for i in range(5)
            ]
            minimum_gaps_period_wide = [
                min(panel[2][0][0]-panel[i][0][1] for panel in bounded) if i != 2 else 0
                for i in range(5)
            ]
            range_four_minus_five = [
                min(panel[3][0]-panel[4][0] for panel in midpoint_scores),
                max(panel[3][0]-panel[4][0] for panel in midpoint_scores),
            ]
            structured[name] = {
                "windows": windows, "midpoint_winner_counts": dict(sorted(midpoint_counts.items())),
                "period_wide_certified_winner_counts": dict(sorted(guaranteed_winners.items())),
                "minimum_midpoint_score_gap_window_3_minus_others": minimum_gaps_at_midpoints,
                "lower_period_wide_score_gap_window_3_minus_others": minimum_gaps_period_wide,
                "score_gap_window_4_minus_5_at_midpoints": range_four_minus_five,
                "nightly_mean_fit_at_midpoints": [nominal(setup(mean_nights,jitter,split),p) for p in midpoints],
                "all_43_fit_at_midpoints": [nominal(setup(data,jitter,split),p) for p in midpoints],
            }
        outcomes[str(int(jitter))] = structured
    return {
        "exposures": len(data), "nights": len(by_night), "panels": len(alternative_panels),
        "periods_days": WINDOWS, "transit_epoch_bjd_minus_2457000": T0,
        "transit_epoch_interval_days": T0_RADIUS, "fits_by_fixed_jitter_ms": outcomes,
    }


def compare(a, b):
    if isinstance(a,float):
        assert abs(a-b) <= 1e-9*max(1,abs(a))
    elif isinstance(a,list):
        for left,right in zip(a,b,strict=True):
            compare(left,right)
    elif isinstance(a,dict):
        assert a.keys() == b.keys()
        for field in a:
            compare(a[field],b[field])
    else:
        assert a == b


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-results",type=Path)
    args = parser.parse_args()
    folder = Path(__file__).parent
    path = folder / "rv.csv"
    computed = summary(read_rows(path))
    computed["table_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    payload = json.dumps(computed,sort_keys=True,indent=2)+"\n"
    if args.write_results:
        args.write_results.write_text(payload)
    else:
        compare(json.loads(payload),json.loads((folder/"results.json").read_text()))
        print("PASS: 60 nightly panels, exact design identities, and continuous period enclosures")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Exact correlation-order changes along a rank-one update from the 2020 observation."""
import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
import math
from pathlib import Path

import numpy as np
import pandas as pd

DIGEST = "b0ebb74a8d1b5b1bc9033fc46a6dcc578736afff8ce1e1086b7840f2649e79b3"
UNITS = 10**12


def sgn(x):
    return int(x > 0) - int(x < 0)


def trim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return p


def multiply(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i+j] += x*y
    return result


def eval_poly(poly, x):
    value = 0
    for coefficient in reversed(poly):
        value = value*x + coefficient
    return value


def remainder(dividend, divisor):
    left = trim(dividend)
    while len(left) >= len(divisor):
        shift = len(left) - len(divisor)
        lead = Fraction(left[-1], divisor[-1])
        for i, value in enumerate(divisor):
            left[i+shift] -= value * lead
        left = trim(left)
    return left


def sturm(poly):
    # Normalizing by positive factors preserves all sign variations.
    p = trim(poly)
    derivative = [i*p[i] for i in range(1, len(p))]
    sequence = [p] if not derivative else [p, derivative]
    while len(sequence) >= 2:
        nxt = remainder(sequence[-2], sequence[-1])
        if not nxt:
            break
        sequence.append([-value / abs(nxt[-1]) for value in nxt])
    return sequence


def variations(seq, x):
    nonzero = [z for p in seq if (z := sgn(eval_poly(p, x)))]
    return sum(a != b for a,b in zip(nonzero, nonzero[1:]))


def roots_in_unit(poly):
    seq = sturm(poly)
    left, right = Fraction(0), Fraction(1)
    pending = [(left, right, variations(seq, left), variations(seq, right))]
    result = []
    while pending:
        left, right, a, b = pending.pop()
        if a == b:
            continue
        if a-b == 1 and right-left <= Fraction(1, 2**32):
            result.append((left, right))
            continue
        middle = (left + right)/2
        vm = variations(seq, middle)
        pending.extend([(middle, right, vm, b), (left, middle, a, vm)])
    return sorted(result)


def scatter(x, y, new_x, new_y):
    n = len(x)
    sx, sy = sum(x), sum(y)
    return ((n+1)*(n*sum(a*b for a,b in zip(x,y)) - sx*sy),
            (n*new_x - sx)*(n*new_y - sy))


def pair_curves(x, y, new_x, new_y):
    return (scatter(x, y, new_x, new_y),
            multiply(scatter(x, x, new_x, new_x), scatter(y, y, new_y, new_y)))


def difference_poly(output, consumption):
    oy, ov = output
    cy, cv = consumption
    first = multiply(multiply(oy, oy), cv)
    second = multiply(multiply(cy, cy), ov)
    poly = trim(x - y for x,y in zip(first,second))
    assert len(poly) <= 4
    return poly


def compare(output, consumption, poly, weight):
    oy, cy = sgn(eval_poly(output[0], weight)), sgn(eval_poly(consumption[0], weight))
    if oy != cy:
        return sgn(oy - cy)
    return oy * sgn(eval_poly(poly, weight))


def rho(curve, t):
    cov, product = curve
    return float(eval_poly(cov,t)) / math.sqrt(float(eval_poly(product,t)))


def direct_correlations(panel, direction, weight):
    n = len(panel) - 1
    extension = panel[:-1].mean(axis=0) + math.sqrt(weight) * direction
    return np.corrcoef(np.vstack([panel[:n], extension]).T)


def rounded_rates(level):
    return [round((Fraction(float(b))/Fraction(float(a)) - 1) * UNITS)
            for a,b in zip(level, level[1:])]


def check_window(source, start):
    year = source[source.year.between(start-1, 2020)]
    real_y = year.pivot(index="year",columns="iso",values="rgdpbarro")
    real_c = year.pivot(index="year",columns="iso",values="rconsbarro")
    names = sorted(set(real_y.dropna(axis=1)).intersection(real_c.dropna(axis=1)))
    assert min(real_y[names].min()) > 0 and min(real_c[names].min()) > 0
    gdp = {name: rounded_rates(real_y[name]) for name in names}
    cons = {name: rounded_rates(real_c[name]) for name in names}
    direct_y = real_y[names].pct_change().dropna().to_numpy()
    direct_c = real_c[names].pct_change().dropna().to_numpy()
    log_y, log_c = np.log1p(direct_y), np.log1p(direct_c)
    diagnostics = []
    for weight in (0, 0.25, 0.5, 1):
        dy = direct_correlations(direct_y, direct_y[-1]-direct_y[:-1].mean(axis=0), weight)
        dc = direct_correlations(direct_c, direct_c[-1]-direct_c[:-1].mean(axis=0), weight)
        diagnostics.append((Fraction(weight), dy-dc))

    summary, roots, late_flips = [], [], []
    grid_deltas = {t: [] for t,_ in diagnostics}
    for (i,a),(j,b) in combinations(enumerate(names),2):
        output = pair_curves(gdp[a][:-1], gdp[b][:-1], gdp[a][-1], gdp[b][-1])
        consumption = pair_curves(cons[a][:-1], cons[b][:-1], cons[a][-1], cons[b][-1])
        poly = difference_poly(output, consumption)
        assert poly and eval_poly(poly, 0) and eval_poly(poly, 1)
        terminal = [compare(output, consumption, poly, k) for k in (0,1)]
        summary.append(terminal)
        n_switches = 0
        for left,right in roots_in_unit(poly):
            left_sign = compare(output, consumption, poly, left)
            right_sign = compare(output, consumption, poly, right)
            assert left_sign and right_sign
            if left_sign != right_sign:
                for now, expectation in (
                    (max(0., float(left)-1e-5), left_sign),
                    (min(1., float(right)+1e-5), right_sign),
                ):
                    pairs = [panel[:, [i,j]] for panel in (direct_y,direct_c)]
                    actual = [
                        direct_correlations(pair, pair[-1]-pair[:-1].mean(axis=0), now)[0,1]
                        for pair in pairs
                    ]
                    assert sgn(actual[0]-actual[1]) == expectation
                n_switches += 1
                roots.append({"countries": [a,b], "weight_lower": float(left),
                              "weight_upper": float(right), "signs": [left_sign,right_sign]})
        assert n_switches % 2 == int(terminal[0] != terminal[1])
        if terminal[0] != terminal[1]:
            late_flips.append([a,b])
        for t, direct in diagnostics:
            delta = rho(output,t) - rho(consumption,t)
            assert abs(delta - direct[i,j]) < 3e-10, (start, a, b, t, delta, direct[i,j])
            assert compare(output, consumption, poly, t) == sgn(direct[i,j])
            grid_deltas[t].append(delta)

    upper = np.triu_indices(len(names),1)
    log_baseline = (np.corrcoef(log_y[:-1].T)-np.corrcoef(log_c[:-1].T))[upper]
    log_included = (np.corrcoef(log_y.T)-np.corrcoef(log_c.T))[upper]
    return {
        "countries": names,
        "years_in_baseline": len(direct_y)-1,
        "pairs": len(summary),
        "grid": {str(t): {"mean_output_minus_consumption_correlation": round(np.mean(v),9),
                         "output_greater_pairs": sum(x>0 for x in v)}
                 for t,v in grid_deltas.items()},
        "switches_between_baseline_and_2020": {
            "output_to_consumption": sum(b > a for b,a in summary),
            "consumption_to_output": sum(b < a for b,a in summary),
            "pairs": late_flips,
        },
        "interior_strict_switches": roots,
        "log_growth_endpoint_sensitivity": {
            "baseline_gap": round(np.mean(log_baseline),9),
            "including_2020_gap": round(np.mean(log_included),9),
            "pairs_switching": int(sum(np.sign(log_baseline) != np.sign(log_included))),
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stata_file", type=Path)
    args = parser.parse_args()
    assert sha256(args.stata_file.read_bytes()).hexdigest() == DIGEST
    # Independent exact polynomials exercise a cubic with three distinct roots
    # and a repeated root. All isolating intervals have rational endpoints.
    for roots in [(Fraction(1, 3), Fraction(3, 7), Fraction(5, 8)),
                  (Fraction(1, 5), Fraction(1, 5), Fraction(7, 9))]:
        p = [1]
        for root in roots:
            p = multiply(p, [-root,1])
        intervals = roots_in_unit(p)
        assert len(intervals) == len(set(roots))
        assert all(lo <= root <= hi for root,(lo,hi) in zip(sorted(set(roots)),intervals))

    data = pd.read_stata(args.stata_file, columns=["iso","year","rgdpbarro","rconsbarro"],
                         convert_categoricals=False)
    out = {str(start): check_window(data,start) for start in (1951,1970,1990,2008)}
    print(json.dumps({"input_sha256": DIGEST, "simple_growth_integer_scale": UNITS,
                      "baseline_start_years": out}, indent=2))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Exact timing residuals for normalized hemispheric solar cycles."""

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
from itertools import product
import json
from math import lcm, sqrt
from pathlib import Path

COLUMNS = {
    "composite": (0, 1), "composite_smoothed": (2, 3),
    "area_reconstruction": (4, 5), "area_reconstruction_smoothed": (6, 7),
    "temmer_recalibration": (8, 9), "temmer_recalibration_smoothed": (10, 11),
    "SILSO": (12, 13), "SILSO_smoothed": (14, 15),
}
BOUNDARY_MONTHS = 6
INPUT_SHA256 = {
    "catalogue-b.txt": "3dc9b4a21e543a6d54db2f7a4f41e555b6709592a610249eadc0f8cd65a24d66",
    "minima.csv": "7dfb1e9debb427193528193a6c45c8505e9fb9662124f057b431b7d09dea5f25",
}


def month(year, month_of_year):
    return int(year)*12+int(month_of_year)-1


def records(path):
    monthly = {}
    for line in path.read_text().splitlines():
        date, *values = line.split()
        year, number = date.split("-")
        monthly[month(year, number)] = tuple(int(v.replace(".", "")) for v in values)
    assert len(monthly) == 1758 and list(monthly) == list(range(min(monthly), max(monthly)+1))
    assert all(len(v) == 16 for v in monthly.values())
    return monthly


def minima(path):
    table = [line.split(";") for line in path.read_text(encoding="latin-1").splitlines()]
    return {int(cycle): month(year, number) for cycle, year, number, *_ in table
            if cycle.isdigit() and 12 <= int(cycle) <= 25}


def quantile_cells(north, south):
    """The joint quantile step function. The unit mass is integer scale."""
    total_n, total_s = sum(north), sum(south)
    scale = lcm(total_n, total_s, 10)
    n = iter((i,x*(scale//total_n)) for i,x in enumerate(north) if x)
    s = iter((i,x*(scale//total_s)) for i,x in enumerate(south) if x)
    i, remaining_n = next(n)
    j, remaining_s = next(s)
    cursor = 0
    while cursor < scale:
        take = min(remaining_n, remaining_s)
        yield i, j, cursor, cursor+take, scale
        cursor += take
        remaining_n -= take
        remaining_s -= take
        if cursor < scale:
            if not remaining_n:
                i, remaining_n = next(n)
            if not remaining_s:
                j, remaining_s = next(s)


def width_for_mass(weights, mass, percentage):
    values = sorted(weights)
    best = values[-1]-values[0]
    high = current = 0
    for low, start in enumerate(values):
        while high < len(values) and 100*current < percentage*mass:
            current += weights[values[high]]
            high += 1
        if 100*current < percentage*mass:
            break
        best = min(best, values[high-1]-start)
        current -= weights[start]
    # Independent check by looking at every interval with one less month of width.
    assert sum(weights.values()) == mass
    if best:
        assert all(100*sum(w for k,w in weights.items() if x <= k < x+best)
                   < percentage*mass for x in values)
    assert any(100*sum(w for k,w in weights.items() if x <= k <= x+best)
               >= percentage*mass for x in values)
    return best


def distribution_median(weights):
    running = 0
    total = sum(weights.values())
    for value, weight in sorted(weights.items()):
        running += weight
        if 2*running >= total:
            return value
    raise AssertionError("Empty distribution")


def compare_profiles(north, south, independent=False):
    lags = Counter()
    full_lags = Counter()
    quarter_lags = {}
    n1 = s1 = n2 = s2 = ns = central_mass = 0
    for i,j,left,right,scale in quantile_cells(north,south):
        full_lags[j-i] += right-left
        for quarter in (1, 3):
            if 4*left < quarter*scale <= 4*right:
                quarter_lags[quarter] = j-i
        weight = max(0, min(right, 9*scale//10)-max(left, scale//10))
        if not weight:
            continue
        lags[j-i] += weight
        central_mass += weight
        n1 += weight*i
        s1 += weight*j
        n2 += weight*i*i
        s2 += weight*j*j
        ns += weight*i*j
    assert sum(full_lags.values()) == scale
    assert central_mass == 8*scale//10
    translated_variance = Fraction(
        (n2+s2-2*ns)*central_mass-(s1-n1)**2, central_mass**2
    )
    var_n = n2*central_mass-n1*n1
    var_s = s2*central_mass-s1*s1
    cov = ns*central_mass-n1*s1
    assert cov > 0
    affine_variance = Fraction(var_s*var_n-cov**2, var_n*central_mass**2)
    assert 0 <= affine_variance <= translated_variance
    center = distribution_median(full_lags)
    if independent:
        # Independently integrate the discrete CDF difference after translating north.
        run = error = 0
        start = min(0,center)
        stop = max(len(south),len(north)+center)
        for index in range(start,stop):
            run += (north[index-center]*(scale//sum(north))
                    if 0 <= index-center < len(north) else 0)
            run -= south[index]*(scale//sum(south)) if 0 <= index < len(south) else 0
            error += abs(run)
        assert run == 0 and error == sum(w*abs(k-center) for k,w in full_lags.items())
    return {
        "full_median_lag": center,
        "central_l1_lag": distribution_median(lags),
        "central_mean_lag": Fraction(s1-n1, central_mass),
        "central_translation_rms_squared": translated_variance,
        "central_affine_rms_squared": affine_variance,
        "central_affine_scale": Fraction(cov, var_n),
        "one_quarter_lag": quarter_lags[1],
        "three_quarters_lag": quarter_lags[3],
        "central_lag_min": min(lags),
        "central_lag_max": max(lags),
        "central_90_width": width_for_mass(lags, central_mass, 90),
        "central_at_least_three_months_north_leads": Fraction(
            sum(w for k,w in lags.items() if k >= 3), central_mass),
        "central_at_least_three_months_south_leads": Fraction(
            sum(w for k,w in lags.items() if k <= -3), central_mass),
    }


def profile(monthly, lo, hi, pair):
    cols = tuple([monthly[i][j] for i in range(lo,hi)] for j in pair)
    if min(map(min, cols)) < 0:
        return None
    return cols


def serial(value):
    return [value.numerator,value.denominator] if isinstance(value,Fraction) else value


def summary(monthly, boundary):
    answer = {}
    for cycle in range(12,25):
        low, high = boundary[cycle], boundary[cycle+1]
        alternatives = []
        by_source = {}
        offsets = range(-BOUNDARY_MONTHS, BOUNDARY_MONTHS+1)
        for source,pair in COLUMNS.items():
            if profile(monthly,low-BOUNDARY_MONTHS,high+BOUNDARY_MONTHS,pair) is None:
                continue
            central = compare_profiles(*profile(monthly,low,high,pair), independent=True)
            samples = [compare_profiles(*profile(monthly,low+a,high+b,pair))
                       for a,b in product(offsets,repeat=2)]
            alternatives.extend(samples)
            by_source[source] = {
                "published_boundary_fit": {k:serial(v) for k,v in central.items()},
                "sample_count": len(samples),
                "range_over_boundaries": {
                    k:[serial(min(row[k] for row in samples)),serial(max(row[k] for row in samples))]
                    for k in central
                },
            }
        center = by_source["composite"]["published_boundary_fit"]
        answer[str(cycle)] = {
            "source_results": by_source,
            "alternative_count": len(alternatives),
            "all_sources_and_boundary_ranges": {
                k:[serial(min(r[k] for r in alternatives)),serial(max(r[k] for r in alternatives))]
                for k in center
            },
        }
    return answer


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--input-dir", type=Path, required=True)
    args = parser.parse_args()
    folder = Path(__file__).parent
    inputs = [args.input_dir / name for name in INPUT_SHA256]
    hashes = {p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs}
    if hashes != INPUT_SHA256:
        raise ValueError(f"Input hashes differ from pinned sources: {hashes}")
    monthly, boundary = records(inputs[0]), minima(inputs[1])
    result = {"cycles": summary(monthly,boundary), "sha256": hashes}
    for cycle, row in result["cycles"].items():
        r = row["all_sources_and_boundary_ranges"]
        print(cycle,len(row["source_results"]), "width",r["central_90_width"],
              "median",r["central_l1_lag"],
              "rms",*[round(sqrt(Fraction(*v)),2) for v in r["central_translation_rms_squared"]],
              "aff",*[round(sqrt(Fraction(*v)),2) for v in r["central_affine_rms_squared"]],
              "reversal fractions",
              *[[round(Fraction(*v),3) for v in r[k]] for k in
                ("central_at_least_three_months_north_leads","central_at_least_three_months_south_leads")])
    output = folder / "results.json"
    if args.write:
        output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    else:
        assert result == json.loads(output.read_text())
        print("PASS: exact quantile matches and independent shift checks")


if __name__ == "__main__":
    main()

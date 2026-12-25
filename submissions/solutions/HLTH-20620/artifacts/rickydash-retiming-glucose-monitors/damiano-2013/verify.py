"""Independent Poppler-SVG extraction, time-alignment DP and assignment checks."""

import argparse
from bisect import bisect_left, bisect_right
from collections import defaultdict
from hashlib import sha256
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import xml.etree.ElementTree as ET

import numpy as np
from scipy.optimize import linear_sum_assignment


NUMBER = re.compile(r"[-+]?(?:\d+(?:\.\d*)?|\.\d+)(?:[Ee][-+]?\d+)?")
NAMES = ("Navigator", "Seven Plus", "Guardian")
STEPS = 13_344
PDF_SHA = "062a1c4138212e51304e4bf706c27c6e0e426b85d5f00818b1a97e7ca641c9fa"


def svg_points(node):
    transform = list(map(float, NUMBER.findall(node.attrib["transform"])))
    a, b, c, d, tx, ty = transform
    assert b == c == 0
    coords = list(map(float, NUMBER.findall(node.attrib["d"])))
    return [(a*x+tx, d*y+ty) for x, y in zip(coords[::2], coords[1::2])]


def decode_svg(svg):
    markers = {name: [] for name in NAMES}
    vertical_ticks, grid_lines = set(), set()
    for path in ET.parse(svg).iter("{http://www.w3.org/2000/svg}path"):
        attrs = path.attrib
        if "stroke" not in attrs or "transform" not in attrs:
            continue
        red, green, blue = map(float, NUMBER.findall(attrs["stroke"]))
        ops = "".join(re.findall(r"[MLCZ]", attrs["d"]))
        if ops not in {"ML", "MCCCCZM", "MLLLZM"}:
            continue
        points = svg_points(path)
        xs, ys = zip(*points)
        lo, hi, top, bottom = min(xs), max(xs), min(ys), max(ys)
        center = ((lo+hi)/2, (top+bottom)/2)
        width, height = hi-lo, bottom-top
        if max(red, green, blue) < 23:
            if ops == "MCCCCZM" and 1.8 < width < 2.05 and 1.8 < height < 2.05:
                markers["Navigator"].append(center)
            elif ops == "ML" and width < 0.01 and 2.58 < height < 2.74 and 70 < top < 90:
                vertical_ticks.add(round(center[0], 2))
            elif ops == "ML" and width > 500 and height < 0.01:
                grid_lines.add(round(center[1], 2))
        elif blue > 50 and red < 30 and ops == "ML" and width < 0.01 and 2.82 < height < 2.94:
            # Use the vertical stroke of each blue plus. The primary parser used the horizontal.
            markers["Seven Plus"].append(center)
        elif green > 50 and red < 30 and ops == "MLLLZM" and 1.46 < width < 1.58 and 1.46 < height < 1.58:
            markers["Guardian"].append(center)
    hours = sorted(vertical_ticks)
    lines = sorted(grid_lines, reverse=True)
    assert len(hours) == 49 and len(lines) == 7, (len(hours), lines)
    # Infer the y scale from the long 50 and 250 mg/dL grid lines and test 3 interior labels.
    y50, y250 = lines[1], lines[-2]
    def glucose(y):
        return 50 + 200*(y-y50)/(y250-y50)
    assert [round(glucose(y)) for y in lines[1:-1]] == [50, 70, 120, 180, 250]
    streams = {}
    for name, coords in markers.items():
        backwards = [i for i in range(1, len(coords)) if coords[i][0] < coords[i-1][0] - 0.01]
        assert backwards == [len(coords)-1], (name, backwards)
        buckets = defaultdict(set)
        for x, y in coords[:-1]:
            tick = (x-hours[0])*STEPS/(hours[-1]-hours[0])
            g = glucose(y)
            assert abs(tick-round(tick)) < 0.26 and abs(g-round(g)) < 0.25
            buckets[round(tick)].add(round(g))
        streams[name] = {t: values.pop() for t, values in buckets.items() if len(values) == 1}
    return streams


def time_dp(left, right, radius, exhaustive=False):
    """Suffix dynamic program with one row per reading and cumulative maxima across columns."""
    x = np.array(sorted(left), dtype=np.int64)
    y = np.array(sorted(right), dtype=np.int64)
    prize = (min(len(x), len(y))+1)*(radius+1)
    score = np.zeros((len(x)+1, len(y)+1), dtype=np.int64)
    for i in reversed(range(len(x))):
        gaps = np.abs(x[i]-y)
        take = np.where(gaps <= radius, prize - gaps + score[i+1, 1:], -1)
        row = np.maximum(score[i+1, :-1], take)
        score[i, :-1] = np.maximum.accumulate(row[::-1])[::-1]
    # Each distinct matching has exactly one first edge. Search the eligible
    # optimal first edges lexicographically, then search their disjoint suffixes.
    def next_edges(i, j):
        goal = score[i, j]
        while i < len(x) and score[i, j] == goal:
            low = max(j, bisect_left(y, x[i]-radius))
            high = bisect_right(y, x[i]+radius)
            for k in range(low, high):
                if prize - abs(x[i]-y[k]) + score[i+1, k+1] == goal:
                    yield i, k
            i += 1

    stack = [(0, 0, ())]
    while stack:
        i, j, prefix = stack.pop()
        if score[i, j] == 0:
            yield prefix
            if not exhaustive:
                return
            continue
        for a, b in reversed(list(next_edges(i, j))):
            stack.append((a+1, b+1, prefix+((int(x[a]), int(y[b])),)))


def independent_costs(x, y, assignment):
    if not x:
        return 0, 0
    balance = np.bincount(x, minlength=1+max(x+y)) - np.bincount(y, minlength=1+max(x+y))
    floor = int(abs(np.cumsum(balance)).sum())
    if assignment:
        costs = np.abs(np.array(x)[:, None] - np.array(y))
        rows, cols = linear_sum_assignment(costs)
        assert int(costs[rows, cols].sum()) == floor
    return sum(abs(a-b) for a, b in zip(x, y)), floor


def alternate_weights(source, scenario):
    people = defaultdict(list)
    total = baseline = 0
    for f in scenario["complete_visits"]:
        for cell in scenario["by_figure"][f].values():
            a, b, n = cell["original_sum_mg_dl"], cell["minimum_sum_mg_dl"], cell["n"]
            people[source[f]["anonymous_participant"]].append((Fraction(a, n), Fraction(b, n)))
            total += b
            baseline += a
    means = {k: tuple(sum(v)/len(cells) for v in zip(*cells)) for k, cells in people.items()}
    def ratio(keys):
        obs, best = map(sum, zip(*(means[k] for k in keys)))
        return round(float(best/obs), 8)
    return {"people": len(people), "equal_participant_fraction": ratio(people),
            "pair_observation_weighted_fraction": round(total/baseline, 8),
            "leave_one_participant_out_range": [min(ratio(people.keys()-{k}) for k in people),
                                               max(ratio(people.keys()-{k}) for k in people)]}


def main(pdf, saved):
    assert sha256(pdf.read_bytes()).hexdigest() == PDF_SHA
    j = json.loads(saved.read_text())
    pairs = list(combinations(NAMES, 2))
    checked = nonempty_primary = coordinate_count = 0
    tie_cells = defaultdict(dict)
    with TemporaryDirectory() as temp:
        for number in range(1, 13):
            page = str(number+10)
            svg = Path(temp) / "figure.svg"
            subprocess.run(["pdftocairo", "-f", page, "-l", page, "-svg", str(pdf), str(svg)], check=True)
            streams = decode_svg(svg)
            coords = [[name, sorted(streams[name].items())] for name in NAMES]
            digest = sha256(json.dumps(coords, separators=(",", ":")).encode()).hexdigest()
            assert digest == j["source"][str(number)]["coordinate_sha256"], number
            coordinate_count += sum(map(len, streams.values()))
            for scenario, report in j["results"].items():
                radius = report["max_separation_cells"]
                for a, b in pairs:
                    x, y = streams[a], streams[b]
                    if scenario == "120s_clock_window":
                        x, y = ({t:g for t, g in d.items() if 0 <= t <= STEPS} for d in (x, y))
                    original = report["by_figure"][str(number)][a+" / "+b]
                    tied = original["timing_optima"] > 1
                    paths = time_dp(x, y, radius, exhaustive=tied)
                    aligned = next(paths)
                    full_solver = scenario == "120s" and bool(aligned)
                    costs = independent_costs([x[t] for t, _ in aligned], [y[u] for _, u in aligned],
                                              full_solver)
                    assert len(aligned) == original["n"]
                    assert sum(abs(t-u) for t, u in aligned) == original["time_gap_sum_cells"]
                    assert costs == (original["original_sum_mg_dl"], original["minimum_sum_mg_dl"])
                    checked += 1
                    nonempty_primary += full_solver
                    if tied:
                        outcomes, count = {costs}, 1
                        for alt in paths:
                            assert len(alt) == len(aligned)
                            outcomes.add(independent_costs([x[t] for t, _ in alt], [y[u] for _, u in alt], False))
                            count += 1
                        assert count == original["timing_optima"]
                        tie_cells[scenario][(str(number), a+" / "+b)] = outcomes
    sensitivity = {}
    for scenario, uncertain in tie_cells.items():
        group = j["results"][scenario]
        alternatives = []
        for fig in group["complete_visits"]:
            for pair, cell in group["by_figure"][fig].items():
                sums = uncertain.get((fig, pair), [(cell["original_sum_mg_dl"], cell["minimum_sum_mg_dl"])])
                alternatives.append([(Fraction(a, cell["n"]), Fraction(b, cell["n"])) for a, b in sums])
        ratios = []
        for option in product(*alternatives):
            observed, floor = map(sum, zip(*option))
            ratios.append(floor/observed)
        sensitivity[scenario] = {"tied_cells": len(uncertain),
                                 "optima_per_tied_cell": {fig+" "+pair: group["by_figure"][fig][pair]["timing_optima"]
                                                          for fig, pair in uncertain},
                                 "minimum_fraction": round(float(min(ratios)), 8),
                                 "maximum_fraction": round(float(max(ratios)), 8)}
    return {"pdf_sha256": PDF_SHA, "svg_figures": 12, "exact_coordinate_streams": 36,
            "exactly_recovered_wearable_marks": coordinate_count,
            "independent_time_dp_and_cdf_checks": checked, "full_primary_glucose_assignments": nonempty_primary,
            "all_optimal_time_matchings_sensitivity": sensitivity,
            "post_hoc_weight_sensitivity": {s: alternate_weights(j["source"], j["results"][s])
                                           for s in ("120s", "150s")}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pdf", type=Path)
    parser.add_argument("results", type=Path)
    args = parser.parse_args()
    print(json.dumps(main(args.pdf, args.results), indent=2, sort_keys=True))

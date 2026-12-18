"""Cross-check restricted optima with dense assignment and independent Hall neighborhoods."""

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import numpy as np
from scipy.optimize import linear_sum_assignment

from verify import NAMES, PDF_SHA, STEPS, decode_svg, time_dp


def dense_minimum(cost, gap, radius):
    penalty = (len(cost)+1)*(int(cost.max())+1)
    matrix = np.where(gap <= radius, cost, penalty)
    i, j = linear_sum_assignment(matrix)
    if np.any(gap[i, j] > radius):
        return None
    return int(matrix[i, j].sum())


def possible_edges(a, b):
    # Force one edge (x,y), remove its endpoints, then optimally sort the rest.
    # On each cut x<=k<y this increases the cost by 2 if the original balance
    # is nonpositive. For y<=k<x the obstruction is a nonnegative balance.
    counts = Counter(a.tolist())
    counts.subtract(b.tolist())
    acc = 0
    blocked_up, blocked_down = [0], [0]
    for value in range(max(counts)+1):
        acc += counts[value]
        blocked_up.append(blocked_up[-1]+(acc <= 0))
        blocked_down.append(blocked_down[-1]+(acc >= 0))
    up, down = np.array(blocked_up), np.array(blocked_down)
    x, y = a[:, None], b[None, :]
    return np.where(x <= y, up[y]-up[x], down[x]-down[y]) == 0


def main(pdf, source, report):
    assert sha256(pdf.read_bytes()).hexdigest() == PDF_SHA
    base = json.loads(source.read_text())
    saved = json.loads(report.read_text())
    horizons_checked = critical_checked = impossible_predecessors = 0
    bounds = {}
    with TemporaryDirectory() as temp:
        for f in range(1, 13):
            svg = Path(temp) / "plot.svg"
            page = str(f+10)
            subprocess.run(["pdftocairo", "-f", page, "-l", page, "-svg", str(pdf), str(svg)], check=True)
            sets = decode_svg(svg)
            for seconds in (120, 150):
                group = saved["initial_match_seconds"][str(seconds)]
                subset = group["by_figure"][str(f)]
                complete = all(cell["n"] for cell in subset.values())
                for first, second in combinations(NAMES, 2):
                    cell = subset[first+" / "+second]
                    x, y = sets[first], sets[second]
                    path = next(time_dp(x, y, seconds*STEPS//172800))
                    assert len(path) == cell["n"]
                    if not path:
                        continue
                    a = np.array([x[t] for t, _ in path])
                    b = np.array([y[u] for _, u in path])
                    gap = abs(np.array([t for t, _ in path])[:, None]-np.array([u for _, u in path]))
                    cost = abs(a[:, None]-b[None, :])
                    unconstrained = dense_minimum(cost, gap, int(gap.max()))
                    baseline = base["results"][str(seconds)+"s"]["by_figure"][str(f)][first+" / "+second]
                    assert unconstrained == cell["unrestricted"]["minimum_cost_sum"] == baseline["minimum_sum_mg_dl"]
                    assert int(np.trace(cost)) == cell["original_cost_sum"] == baseline["original_sum_mg_dl"]
                    for key, check in cell["minutes"].items():
                        best = dense_minimum(cost, gap, int(key)*60*STEPS//172800)
                        assert best == check["cost_sum"] == check["dual_sum"]
                        horizons_checked += 1
                        if complete:
                            bounds.setdefault((seconds, key), []).append(
                                (Fraction(best, len(path)), Fraction(cell["original_cost_sum"], len(path)),
                                 Fraction(unconstrained, len(path))))

                    cert = cell["unrestricted"]
                    r = cert["critical_cells"]
                    assert dense_minimum(cost, gap, r) == unconstrained
                    previous = dense_minimum(cost, gap, r-1)
                    assert previous is None or previous > unconstrained
                    impossible_predecessors += previous is None
                    left = [i for lo, hi in cert["previous_radius_hall_left_ranges"] for i in range(lo, hi+1)]
                    assert len(set(left)) == len(left) == cert["previous_radius_hall_left_n"]
                    assert min(left) >= 0 and max(left) < len(path)
                    good = possible_edges(a, b)
                    neighbors = np.any(good[left] & (gap[left] <= r-1), axis=0)
                    assert int(neighbors.sum()) == cert["previous_radius_hall_neighbor_n"] < len(left)
                    critical_checked += 1
    for (seconds, key), cells in bounds.items():
        best, original, minimum = map(sum, zip(*cells))
        summary = saved["initial_match_seconds"][str(seconds)]["equal_complete_visits"]["minutes"][key]
        assert round(float(best/len(cells)), 6) == summary["minimum_mad_mg_dl"]
        assert round(float(best/original), 8) == summary["fraction_of_original"]
        assert round(float((original-best)/(original-minimum)), 8) == summary["fraction_of_unrestricted_improvement"]
    return {"pdf_sha256": PDF_SHA, "independent_dense_bounded_assignments": horizons_checked,
            "verified_critical_radii_and_hall_witnesses": critical_checked,
            "predecessors_with_no_feasible_perfect_match": impossible_predecessors,
            "predecessors_with_strictly_higher_cost": critical_checked-impossible_predecessors,
            "complete_visit_weighting_checks": len(bounds)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pdf", type=Path)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    print(json.dumps(main(args.pdf, args.baseline, args.report), indent=2, sort_keys=True))

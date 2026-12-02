"""Certify minimum glucose costs with bounded time separation on fixed support."""

import argparse
from collections import deque
from fractions import Fraction
import hashlib
import json
from pathlib import Path
from statistics import median

import numpy as np
import pymupdf
from scipy.optimize import linear_sum_assignment
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import min_weight_full_bipartite_matching

from analyze import DIGEST, DURATION, GRID, PANEL_PAIRS, chart_digest, read_panel
from audit import edges_within, nearest_assignment


HORIZONS = (5, 10, 15, 30, 60)


def fixed_cost(cost, lag, radius):
    left, right = np.nonzero(lag <= radius)
    # SciPy sparse matching treats zero as absent. Adding 1 to each allowed
    # cost adds precisely n to every perfect assignment.
    allowed_costs = cost[left, right]
    graph = csr_matrix((allowed_costs+1, (left, right)), shape=cost.shape)
    rows, partner = min_weight_full_bipartite_matching(graph)
    assert np.array_equal(rows, np.arange(len(rows))) and len(set(partner)) == len(rows)
    assert np.all(lag[rows, partner] <= radius)
    selected_cost = cost[rows, partner]

    # Dual constraints after imposing equality on matched edges give directed
    # difference inequalities on right vertices. Relax from a zero super-source.
    start = partner[left]
    weight = allowed_costs - selected_cost[left]
    potential = np.zeros(len(rows), dtype=np.int64)
    for _ in range(len(rows)):
        lower = potential.copy()
        np.minimum.at(lower, right, potential[start] + weight)
        if np.array_equal(lower, potential):
            break
        potential = lower
    u = selected_cost - potential[partner]
    assert np.all(u[left]+potential[right] <= allowed_costs)
    primal, dual = int(selected_cost.sum()), int(u.sum()+potential.sum())
    assert primal == dual
    return {"cost_sum": primal, "dual_sum": dual, "allowed_edges": len(left)}


def tight_edges(a, b, cost):
    # f(k+1)-f(k) = -sign(F_a(k)-F_b(k)), using cumulative counts.
    # Then f(a)-f(b) <= |a-b|, and the total dual value is exactly W1.
    size = int(max(a.max(), b.max()))+1
    balance = np.cumsum(np.bincount(a, minlength=size)-np.bincount(b, minlength=size))
    potential = np.r_[0, np.cumsum(-np.sign(balance[:-1]))]
    reduced = cost - potential[a, None] + potential[b][None, :]
    minimum = int(abs(np.sort(a)-np.sort(b)).sum())
    assert reduced.min() >= 0 and int(potential[a].sum()-potential[b].sum()) == minimum
    return reduced == 0, minimum


def index_ranges(indices):
    spans = []
    for index in map(int, np.flatnonzero(indices)):
        if spans and spans[-1][1]+1 == index:
            spans[-1][1] = index
        else:
            spans.append([index, index])
    return spans


def critical_radius(a, b, cost, lag):
    tight, minimum = tight_edges(a, b, cost)
    def match(radius):
        graph = tight & (lag <= radius)
        # In a full assignment with 0/1 costs, the allowed edges form a
        # maximum-cardinality matching, since every partial matching can be
        # completed by using arbitrary edges of the complete bipartite graph.
        rows, cols = linear_sum_assignment(~graph)
        chosen = np.where(graph[rows, cols], cols, -1)
        return graph, chosen

    low, high = -1, int(lag.max())
    while high-low > 1:
        mid = (low+high)//2
        _, chosen = match(mid)
        if (chosen >= 0).all():
            high = mid
        else:
            low = mid
    _, witness = match(high)
    assert np.all(witness >= 0) and len(set(witness)) == len(a)
    assert int(cost[np.arange(len(a)), witness].sum()) == minimum
    graph, partial = match(high-1)
    covered = partial >= 0
    inverse = np.full(len(b), -1, dtype=int)
    inverse[partial[covered]] = np.flatnonzero(covered)
    reached_left, neighbors = ~covered, np.zeros(len(b), dtype=bool)
    queue = deque(np.flatnonzero(reached_left))
    while queue:
        i = queue.popleft()
        for j in np.flatnonzero(graph[i]):
            if neighbors[j]:
                continue
            neighbors[j] = True
            mate = inverse[j]
            assert mate >= 0
            if not reached_left[mate]:
                reached_left[mate] = True
                queue.append(mate)
    assert int(neighbors.sum()) < int(reached_left.sum())
    return {"minimum_cost_sum": minimum, "critical_cells": high,
            "critical_minutes": round(high*DURATION/GRID/60, 6),
            "previous_radius_hall_left_ranges": index_ranges(reached_left),
            "previous_radius_hall_left_n": int(reached_left.sum()),
            "previous_radius_hall_neighbor_n": int(neighbors.sum())}


def analyze_cell(streams, pair, initial_seconds, baseline):
    x, y = (streams[name] for name in pair)
    edges = edges_within(x, y, initial_seconds*GRID//DURATION)
    selected, ways = nearest_assignment(edges)
    assert len(selected) == baseline["n"] and ways == baseline["timing_optima"]
    if not selected:
        return {"n": 0}
    times = np.array(selected, dtype=np.int64)
    a = np.array([x[s] for s in times[:, 0]], dtype=np.int64)
    b = np.array([y[t] for t in times[:, 1]], dtype=np.int64)
    cost = abs(a[:, None]-b[None, :])
    lag = abs(times[:, 0, None]-times[:, 1][None, :])
    original = int(np.trace(cost))
    cert = critical_radius(a, b, cost, lag)
    assert (original, cert["minimum_cost_sum"]) == (baseline["original_sum_mg_dl"], baseline["minimum_sum_mg_dl"])
    restricted = {str(m): fixed_cost(cost, lag, m*60*GRID//DURATION) for m in HORIZONS}
    values = [original] + [v["cost_sum"] for v in restricted.values()] + [cert["minimum_cost_sum"]]
    assert all(i >= j for i, j in zip(values, values[1:]))
    return {"n": len(selected), "original_cost_sum": original, "unrestricted": cert, "minutes": restricted}


def summarize(cells):
    def avg(costs):
        return sum(Fraction(v, cell["n"]) for v, cell in zip(costs, cells))/len(cells)
    original = avg([c["original_cost_sum"] for c in cells])
    floor = avg([c["unrestricted"]["minimum_cost_sum"] for c in cells])
    crit = [c["unrestricted"]["critical_cells"] for c in cells]
    scenarios = {}
    for m in HORIZONS:
        bound = avg([c["minutes"][str(m)]["cost_sum"] for c in cells])
        scenarios[str(m)] = {"minimum_mad_mg_dl": round(float(bound), 6),
                             "fraction_of_original": round(float(bound/original), 8),
                             "fraction_of_unrestricted_improvement": round(float((original-bound)/(original-floor)), 8)
                             if original != floor else None}
    return {"cells": len(cells), "pairs": sum(c["n"] for c in cells), "original_mad_mg_dl": round(float(original), 6),
            "unrestricted_mad_mg_dl": round(float(floor), 6), "minutes": scenarios,
            "critical_minutes_min_median_max": [round(x*DURATION/GRID/60, 6) for x in (min(crit), median(crit), max(crit))],
            "critical_above_one_hour": sum(c*DURATION > 3600*GRID for c in crit)}


def main(pdf, baseline_path):
    assert hashlib.sha256(pdf.read_bytes()).hexdigest() == DIGEST
    prev = json.loads(baseline_path.read_text())
    result = {str(s): {"by_figure": {}} for s in (120, 150)}
    with pymupdf.open(pdf) as doc:
        for figure, page in enumerate(doc.pages(10, 22), 1):
            _, streams, _, _ = read_panel(page)
            f = str(figure)
            assert chart_digest(streams) == prev["source"][f]["coordinate_sha256"]
            for s in (120, 150):
                rows = prev["results"][f"{s}s"]["by_figure"][f]
                result[str(s)]["by_figure"][f] = {
                    " / ".join(pair): analyze_cell(streams, pair, s, rows[" / ".join(pair)]) for pair in PANEL_PAIRS}
    for key, group in result.items():
        figs = group["by_figure"]
        complete = [r for r in figs.values() if all(c["n"] for c in r.values())]
        group["equal_complete_visits"] = summarize([c for r in complete for c in r.values()])
        group["by_pair_all_available_visits"] = {
            name: summarize([rows[name] for rows in figs.values() if rows[name]["n"]]) for name in figs["1"]}
    return {"pdf_sha256": DIGEST, "grid_steps_in_48_hours": GRID,
            "primary_initial_match_seconds": 120, "primary_reassignment_minutes": 15,
            "initial_match_seconds": result}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pdf", type=Path)
    parser.add_argument("baseline", type=Path)
    args = parser.parse_args()
    print(json.dumps(main(args.pdf, args.baseline), indent=2, sort_keys=True))

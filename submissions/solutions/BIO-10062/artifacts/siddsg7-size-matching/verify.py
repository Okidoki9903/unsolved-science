"""Replay the Aleutian Paleodictyon matching bounds from the publisher CSV."""

import argparse
import csv
import hashlib
import io
import json
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from math import floor
from pathlib import Path

import numpy as np
from scipy.optimize import linear_sum_assignment, linprog
from scipy.sparse import coo_matrix, csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

SOURCE_SHA256 = "fd0c8365f233a9984f27465733c1f260ec194f66e6aa84859997f855c589c2f8"
CALIPERS = (Fraction(41, 40), Fraction(21, 20), Fraction(11, 10))
DIAMETER_ERROR = Fraction(1, 20)
AREA_SCALE = 1_000_000


@dataclass(frozen=True)
class Trace:
    image_id: str
    openings: int
    size: Fraction


def load_traces(path):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == SOURCE_SHA256
    groups = defaultdict(lambda: defaultdict(list))
    identifiers = set()
    rows = csv.DictReader(io.StringIO(raw.decode("utf-8-sig")), delimiter=";")
    for row in rows:
        trace = Trace(
            row["Image ID"],
            int(row["Number of openings"]),
            Fraction(row["Mesh size (cm)"]),
        )
        assert trace.image_id and trace.image_id not in identifiers
        assert trace.openings > 0 and trace.size > 0
        identifiers.add(trace.image_id)
        groups[int(row["Station"])][int(row["Morphotype"])].append(trace)
    assert len(identifiers) == 437
    assert all(set(by_type) == {1, 2} for by_type in groups.values())
    return groups


def feasible_edges(first, second, caliper):
    acceptable = np.zeros((len(first), len(second)), dtype=bool)
    metrics = {
        name: np.zeros_like(acceptable, dtype=np.int64)
        for name in (
            "opening_difference_sum",
            "pm1_has_more_openings_pairs",
            "area_proxy_difference_sum_floored_microunits",
            "pm1_has_higher_area_proxy_pairs",
            "pm1_higher_area_proxy_under_5pct_independent_size_error_pairs",
        )
    }
    first_area_proxies = [a.openings / a.size**2 for a in first]
    second_area_proxies = [b.openings / b.size**2 for b in second]
    for i, a in enumerate(first):
        for j, b in enumerate(second):
            if max(a.size, b.size) > caliper * min(a.size, b.size):
                continue
            acceptable[i, j] = True
            delta = a.openings - b.openings
            metrics["opening_difference_sum"][i, j] = delta
            metrics["pm1_has_more_openings_pairs"][i, j] = delta > 0
            metrics["area_proxy_difference_sum_floored_microunits"][i, j] = floor(
                (first_area_proxies[i] - second_area_proxies[j]) * AREA_SCALE
            )
            metrics["pm1_has_higher_area_proxy_pairs"][i, j] = (
                a.openings * b.size**2 > b.openings * a.size**2
            )
            metrics["pm1_higher_area_proxy_under_5pct_independent_size_error_pairs"][i, j] = (
                a.openings * (b.size * (1 - DIAMETER_ERROR))**2
                > b.openings * (a.size * (1 + DIAMETER_ERROR))**2
            )
    return acceptable, metrics


def priority_weight(values):
    weight = max(abs(values.min()), abs(values.max()))
    return 2 * int(weight) * min(values.shape) + 1


def optimize(acceptable, values, cardinality, direction):
    row_count, col_count = acceptable.shape
    priority = priority_weight(values)
    costs = np.zeros((row_count, col_count + row_count), dtype=np.int64)
    costs[:, :col_count] = np.where(acceptable, -priority + direction * values, priority)
    rows, cols = linear_sum_assignment(costs)
    pairs = [[int(i), int(j)] for i, j in zip(rows, cols, strict=True) if j < col_count]
    assert len(pairs) == cardinality and all(acceptable[i, j] for i, j in pairs)
    score = int(sum(values[i, j] for i, j in pairs))
    # Integer vertex potentials independently certify the optimum by weak duality.
    allowed_rows, allowed_cols = np.where(acceptable)
    edge_ids = np.arange(len(allowed_rows))
    incidence = coo_matrix((
        np.ones(2 * len(edge_ids)),
        (np.tile(edge_ids, 2), np.r_[allowed_rows, row_count + allowed_cols]),
    ), shape=(len(edge_ids), row_count + col_count)).tocsr()
    dual = linprog(
        np.ones(row_count + col_count),
        A_ub=-incidence,
        b_ub=direction * values[acceptable] - priority,
        method="highs-ds",
    )
    assert dual.success
    certificate = {
        "value": score,
        "witness": pairs,
        "potentials": [int(round(x)) for x in dual.x],
    }
    check_certificate(acceptable, values, cardinality, direction, certificate)
    return certificate


def check_certificate(acceptable, values, cardinality, direction, certificate):
    row_count, col_count = acceptable.shape
    pairs = certificate["witness"]
    assert len(pairs) == len({i for i, _ in pairs}) == len({j for _, j in pairs}) == cardinality
    assert all(0 <= i < row_count and 0 <= j < col_count and acceptable[i, j] for i, j in pairs)
    score = sum(int(values[i, j]) for i, j in pairs)
    assert score == certificate["value"]
    potentials = certificate["potentials"]
    assert len(potentials) == row_count + col_count
    assert all(type(v) is int and v >= 0 for v in potentials)
    priority = priority_weight(values)
    assert sum(potentials) == cardinality * priority - direction * score
    rows, cols = np.where(acceptable)
    assert all(
        potentials[i] + potentials[row_count + j] >= priority - direction * int(values[i, j])
        for i, j in zip(rows, cols, strict=True)
    )


def station_bounds(by_type, caliper, reference):
    first, second = by_type[1], by_type[2]
    acceptable, metrics = feasible_edges(first, second, caliper)
    graph = csr_matrix(acceptable)
    cardinality = int(np.count_nonzero(maximum_bipartite_matching(graph) >= 0))
    bounds = {}
    for name, values in metrics.items():
        bounds[name] = {}
        for label, direction in (("min", 1), ("max", -1)):
            if reference is None:
                endpoint = optimize(acceptable, values, cardinality, direction)
            else:
                endpoint = reference["bounds"][name][label]
                check_certificate(acceptable, values, cardinality, direction, endpoint)
            bounds[name][label] = endpoint
    return {
        "pm1_rows": len(first),
        "pm2_rows": len(second),
        "allowed_pairs": int(acceptable.sum()),
        "matched_pairs": cardinality,
        "bounds": bounds,
    }


def result_document(groups, reference=None):
    data = {"source_sha256": SOURCE_SHA256, "calipers": {}}
    for caliper in CALIPERS:
        previous = {} if reference is None else reference["calipers"][str(caliper)]["stations"]
        stations = {
            str(station): station_bounds(groups[station], caliper, previous.get(str(station)))
            for station in sorted(groups)
        }
        pairs = sum(station["matched_pairs"] for station in stations.values())
        names = next(iter(stations.values()))["bounds"]
        totals = {
            name: {
                bound: sum(station["bounds"][name][bound]["value"] for station in stations.values())
                for bound in ("min", "max")
            }
            for name in names
        }
        opening_sums = totals["opening_difference_sum"]
        data["calipers"][str(caliper)] = {
            "stations": stations,
            "matched_pairs": pairs,
            "all_station_bounds": totals,
            "mean_opening_difference_bounds_exact": {
                bound: str(Fraction(value, pairs)) for bound, value in opening_sums.items()
            },
        }
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv", type=Path, help="Publisher CSV with the pinned SHA-256")
    parser.add_argument("--write", type=Path, help="Write replay output to this path")
    args = parser.parse_args()
    groups = load_traces(args.csv)
    if args.write:
        result = result_document(groups)
        # Keep the proof arrays compact. The README gives the endpoint table.
        args.write.write_text(json.dumps(result, separators=(",", ":")) + "\n", encoding="utf-8")
    else:
        reference = Path(__file__).with_name("results.json")
        expected = json.loads(reference.read_text(encoding="utf-8"))
        assert result_document(groups, expected) == expected
        print("PASS: 120 optimum certificates and all pooled endpoints checked exactly")


if __name__ == "__main__":
    main()

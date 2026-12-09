#!/usr/bin/env python3
"""Rebuild the published V00 equations and verify their residual-preserving frontier."""

import argparse
import hashlib
import importlib
import json
import os
from pathlib import Path
import sys
import tarfile
import tempfile
from urllib.request import urlretrieve

import numpy as np
from scipy.linalg import eigh
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import breadth_first_order, dijkstra, maximum_flow

COMMIT = "cc0a4b9f36e65470d514f254a3c5cffa463fbd94"
SOURCE = f"https://codeload.github.com/StefCas789/H0DN/tar.gz/{COMMIT}"
SHA256 = "8d54b411108fc085f1bdca777131963d0a909b885d4384db41a5a28f16e676d2"
TARGET = 67.24


def baseline(source):
    sys.path.insert(0, str(source / "h0_constrainer"))
    from h0_constrainer import equations, solver

    main = importlib.import_module("h0_constrainer.main")
    build = equations.build_equations
    captured = {}

    def record(*args, **kwargs):
        model = build(*args, **kwargs)
        captured.update(model)
        return model

    equations.build_equations = record
    old_cwd = Path.cwd()
    try:
        os.chdir(source / "h0_constrainer" / "configs")
        main.main("config.ini")
    finally:
        os.chdir(old_cwd)
        equations.build_equations = build
    return captured, solver.solve_system


def graph(model):
    coefficients = model["coeffs"]
    h = model["ihub"]
    multipliers = np.where(coefficients[:, h] != 0, 5.0, 1.0)
    coordinate_scale = np.ones(coefficients.shape[1])
    coordinate_scale[[model["iabs"], model["iabs_sbf"]]] = -1.0
    coordinate_scale[h] = -0.2
    incidence = coefficients * multipliers[:, None] * coordinate_scale[None, :]
    ground = incidence.shape[1]
    edges = []
    for row in incidence:
        positive = np.flatnonzero(row > 0)
        negative = np.flatnonzero(row < 0)
        assert len(positive) <= 1 and len(negative) <= 1
        assert np.count_nonzero(row) in {1, 2}
        assert np.array_equal(np.abs(row[row != 0]), np.ones(np.count_nonzero(row)))
        u = int(positive[0]) if len(positive) else ground
        v = int(negative[0]) if len(negative) else ground
        edges.append((u, v))
    return np.array(edges), incidence, multipliers, h, ground


def minimax(edges, lengths, source, target, cap_delta):
    # Represent parallel edges by their shortest member in Dijkstra's graph.
    size = max(source, target, int(edges.max())) + 1
    length_matrix = np.full((size, size), np.inf)
    row_index = {}
    for row, ((u, v), weight) in enumerate(zip(edges, lengths, strict=True)):
        if weight < length_matrix[u, v]:
            length_matrix[u, v] = length_matrix[v, u] = weight
            row_index[u, v] = row_index[v, u] = row
    rows, cols = np.nonzero(np.isfinite(length_matrix))
    weights = csr_matrix((length_matrix[rows, cols], (rows, cols)), shape=(size, size))
    distance, previous = dijkstra(weights, indices=source, return_predecessors=True)
    assert 0 < distance[target] < np.inf
    value = cap_delta / distance[target]
    potentials = np.minimum(distance, distance[target]) * value
    shifts = potentials[edges[:, 0]] - potentials[edges[:, 1]]
    assert np.all(np.abs(shifts) <= lengths * value + 2e-13)
    path = []
    node = target
    while node != source:
        predecessor = previous[node]
        path.append(row_index[predecessor, node])
        node = predecessor
    path.reverse()
    assert abs(sum(lengths[path]) * value - cap_delta) < 1e-12
    return float(value), [int(i) for i in path], shifts


def minimum_count(edges, ground, hubble, steps, frozen):
    """Produce independently checked integer flow and cut certificates."""
    layers = (ground + 1) * steps
    start, finish = layers, layers + 1
    hard = len(edges) * steps + 1
    capacity = np.zeros((layers + 2, layers + 2), dtype=np.int64)

    def node(vertex, level):
        return vertex * steps + level

    for vertex in range(ground + 1):
        for level in range(1, steps):
            capacity[node(vertex, level), node(vertex, level - 1)] += hard
    for level in range(steps):
        capacity[start, node(hubble, level)] += hard
        capacity[node(ground, level), finish] += hard
    for (u, v), fixed in zip(edges, frozen, strict=True):
        for level in range(steps):
            weight = hard if fixed else 1
            capacity[node(u, level), node(v, level)] += weight
            capacity[node(v, level), node(u, level)] += weight
        for level in range(1, steps):
            capacity[node(u, level), node(v, level - 1)] += hard
            capacity[node(v, level), node(u, level - 1)] += hard

    capacity_sparse = csr_matrix(capacity)
    solution = maximum_flow(capacity_sparse, start, finish)
    flow = solution.flow.toarray()
    assert np.array_equal(flow, -flow.T)
    assert np.all(flow <= capacity)
    balance = flow.sum(axis=1)
    assert balance[start] == -balance[finish] == solution.flow_value
    assert np.all(balance[:layers] == 0)

    reachable = breadth_first_order(
        capacity_sparse - solution.flow, start, return_predecessors=False
    )
    on_source_side = np.isin(np.arange(layers + 2), reachable)
    assert not on_source_side[finish]
    cut = int(capacity[np.ix_(on_source_side, ~on_source_side)].sum())
    assert cut == solution.flow_value
    if cut >= hard:
        return None

    levels = on_source_side[:layers].reshape(-1, steps).sum(axis=1)
    assert levels[ground] == 0 and levels[hubble] == steps
    differences = levels[edges[:, 0]] - levels[edges[:, 1]]
    assert np.max(np.abs(differences)) <= 1
    assert np.all(differences[frozen] == 0)
    assert np.count_nonzero(differences) == cut
    return cut, levels


def calculate(source):
    model, solve = baseline(source)
    fit = solve(model)
    edges, incidence, multipliers, h, ground = graph(model)
    names = model["eq_descr"]
    sigmas = np.sqrt(np.diag(model["covar"])) * multipliers
    maser = np.array([name.startswith("mm ") for name in names])
    group = np.array([name.startswith("Distance modulus match ") for name in names])
    hosts = np.array([name.startswith("Host ") for name in names])
    intercepts = (model["coeffs"][:, h] != 0) & ~maser
    ladder = ~maser
    assert (len(edges), ground, maser.sum(), group.sum(), hosts.sum(), intercepts.sum()) == (
        255, 64, 5, 13, 166, 2
    )
    assert abs(fit["h0_value"] - 73.4988) < 5e-5
    assert abs(fit["chi2"] - 117.5597) < 5e-5
    delta = 5.0 * np.log10(fit["h0_value"] / TARGET)
    values, eigenvectors = eigh(model["covar"])
    null = eigenvectors[:, values < 1e-10]
    assert fit["covar_rank"] == 183 and null.shape[1] == 72
    support_error = np.max(np.abs(null.T @ model["coeffs"]))
    assert support_error < 1e-12

    scenarios = {
        "full_uniform": (np.ones(len(edges), dtype=bool), np.ones(len(edges))),
        "full_scaled_by_marginal_sigma": (np.ones(len(edges), dtype=bool), sigmas),
        "ladder_uniform": (ladder, np.ones(len(edges))),
        "ladder_scaled_by_marginal_sigma": (ladder, sigmas),
        "ladder_scaled_group_ties_fixed": (ladder, np.where(group, 0.0, sigmas)),
        "ladder_scaled_host_distances_fixed": (ladder, np.where(hosts, 0.0, sigmas)),
        "ladder_scaled_intercepts_fixed": (ladder, np.where(intercepts, 0.0, sigmas)),
        "ladder_scaled_hosts_and_intercepts_fixed": (
            ladder, np.where(hosts | intercepts, 0.0, sigmas)
        ),
    }
    minimax_results = {}
    for label, (include, row_scales) in scenarios.items():
        rows = np.flatnonzero(include)
        length_subset = row_scales[include]
        value, path, _ = minimax(edges[include], length_subset, ground, h, delta)
        # Independent optimization in the design matrix coordinates.
        design = incidence[include]
        inequality = np.column_stack((np.vstack((design, -design)), -np.tile(length_subset, 2)))
        objective = np.zeros(ground + 1)
        objective[-1] = 1.0
        equality = np.zeros_like(objective)
        equality[h] = 1.0
        lp = linprog(
            objective, A_ub=inequality, b_ub=np.zeros(len(inequality)),
            A_eq=[equality], b_eq=[delta],
            bounds=[(None, None)] * ground + [(0, None)], method="highs",
        )
        assert lp.success and abs(lp.fun - value) < 2e-10
        minimax_results[label] = {
            "minimum": value,
            "path": [names[rows[i]] for i in path],
        }

    support = {}
    largest_residual_difference = 0.0
    largest_chi_squared_difference = 0.0
    for label, include, frozen in (
        ("full", np.ones(len(edges), dtype=bool), np.zeros(len(edges), dtype=bool)),
        ("ladder", ladder, np.zeros(len(edges), dtype=bool)),
        ("ladder_group_ties_fixed", ladder, group),
    ):
        cases = {}
        for steps in (1, 2, 3, 4):
            cut = minimum_count(edges[include], ground, h, steps, frozen[include])
            if cut is None:
                cases[str(steps)] = None
                continue
            count, levels = cut
            all_shifts = (incidence @ levels[:ground]) * delta / steps / multipliers
            shifted = solve({**model, "yval": model["yval"] + all_shifts})
            residual_error = float(np.max(np.abs(shifted["residuals"] - fit["residuals"])))
            chi_error = float(abs(shifted["chi2"] - fit["chi2"]))
            assert abs(shifted["h0_value"] - TARGET) < 2e-9
            assert residual_error < 1e-9 and chi_error < 1e-9
            largest_residual_difference = max(largest_residual_difference, residual_error)
            largest_chi_squared_difference = max(largest_chi_squared_difference, chi_error)
            cases[str(steps)] = {
                "minimum_changed_rows": count,
                "changed_rows_in_witness": [
                    int(i) + 1 for i in np.flatnonzero(include & (all_shifts != 0))
                ],
            }
            assert len(cases[str(steps)]["changed_rows_in_witness"]) == count
        support[label] = cases

    return {
        "source_commit": COMMIT,
        "archive_sha256": SHA256,
        "hubble_baseline": float(fit["h0_value"]),
        "baseline_chi_squared": float(fit["chi2"]),
        "degrees_of_freedom": int(fit["ndof"]),
        "target_hubble": TARGET,
        "row_count": len(edges),
        "ladder_row_count": int(ladder.sum()),
        "design_parameters": ground,
        "covariance_rank": int(fit["covar_rank"]),
        "largest_null_space_projection_of_design": float(support_error),
        "magnitude_equivalent_gap": float(delta),
        "minimax": minimax_results,
        "support_by_number_of_steps": support,
        "largest_residual_difference_in_full_refits": largest_residual_difference,
        "largest_chi_squared_difference_in_full_refits": largest_chi_squared_difference,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="Use an already downloaded source archive")
    parser.add_argument("--output", type=Path, help="Write results instead of comparing the checked record")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        directory = Path(folder)
        archive = args.archive or directory / "source.tar.gz"
        if not args.archive:
            urlretrieve(SOURCE, archive)
        with archive.open("rb") as stream:
            assert hashlib.file_digest(stream, "sha256").hexdigest() == SHA256
        with tarfile.open(archive, "r:gz") as content:
            content.extractall(directory, filter="data")
        results = calculate(directory / f"H0DN-{COMMIT}")
    if args.output:
        args.output.write_text(json.dumps(results, indent=2) + "\n")
    else:
        expected = json.loads(Path(__file__).with_name("results.json").read_text())
        for field in ("hubble_baseline", "baseline_chi_squared", "magnitude_equivalent_gap"):
            assert abs(results[field] - expected[field]) < 1e-9
        for label, case in results["minimax"].items():
            assert abs(case["minimum"] - expected["minimax"][label]["minimum"]) < 1e-9
        for label, cases in results["support_by_number_of_steps"].items():
            for steps, case in cases.items():
                saved = expected["support_by_number_of_steps"][label][steps]
                if case is None or saved is None:
                    assert case is None and saved is None
                else:
                    assert case["minimum_changed_rows"] == saved["minimum_changed_rows"]
        print("PASS: pinned source, GLS refits, eight minimax cases and twelve integer cuts")


if __name__ == "__main__":
    main()

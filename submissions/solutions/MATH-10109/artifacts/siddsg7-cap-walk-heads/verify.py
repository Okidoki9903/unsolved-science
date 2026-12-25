#!/usr/bin/env python3
"""Exact extension of the 33-step cap-set certificate at Linge commit 9e6632a."""

import argparse
import hashlib
import importlib.util
import json
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import permutations, product
from pathlib import Path

SCALE = 10**28
PLACES = 10**23
F = Fraction(5573, 2500)
TILT = Fraction(1000001, 1000000)
SELECTED = {1: (9, 10, 11, 12, 13, 14, 15, 16, 17), 2: (0, 1, 2, 3, 4, 6, 9, 10, 15)}
DIGESTS = {
    "certs/c3.json": "f1b5180ef9ce3cdfb76ec1e84031510a8816590a4020072ab8b4cc7c660347d2",
    "checker_L1/core_g.py": "9d4f4bb524d267cd14771d5cc62e1f5fcaeaaaf424528b65ed39365f76e6c405",
}


def load_source(path):
    for name, digest in DIGESTS.items():
        if hashlib.sha256((path / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Linge certificate hash mismatch for {name}")
    spec = importlib.util.spec_from_file_location("linge_core", path / "checker_L1/core_g.py")
    core = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(core)
    return core, json.loads((path / "certs/c3.json").read_text())


def prices(record):
    rates = {int(k): tuple(map(Fraction, v)) for k, v in record["node_rates"].items()}
    z, s, v, p, q = [Fraction(record["seed"][key]) for key in ("z", "s", "v", "p", "q")]
    beta = z / 3

    def below_root(length, mass, h):
        eta, accepted = rates[length]
        return h > 0 and h * (h - beta * eta * mass) < beta**2 * eta * accepted

    D = 12 + 44 * s
    N = 48 + 2 * D * v
    x, y = (4 + 4 * z) / N, Fraction(1, 16)
    eta, accepted = rates[183]
    U = beta * eta * (3 * x + 180 * y)
    R = beta * accepted / U
    assert below_root(252, Fraction(251, 22), s**251)
    assert below_root(641, 640 / D, v**640)
    assert below_root(144, 137 * x + 6 * y, p**137 * q**6)
    assert below_root(182, 3 * R + 178 * y, p**9 * q**718 / U**3)
    return N * p, 128 * q


def ordered_triples(step, state):
    return {triple for unordered in step.T[state] for triple in permutations(unordered)}


def exclusions(chain, record, state):
    step = chain.F[2]
    supports = defaultdict(lambda: [0] * 4)
    choices = defaultdict(set)
    for row, first, second in ordered_triples(step, state):
        i, j = step.lay.src(first), step.lay.tgt(first)
        supports[row][2 * i + j] |= 1 << step.score[first]
        choices[row].add((i, step.lay.src(second), j, step.lay.tgt(second), step.score[first]))

    first, second = chain.F[:2]
    partners = defaultdict(set)
    for left, right in product(ordered_triples(first, state), ordered_triples(second, state)):
        if any(first.lay.tgt(a) != second.lay.src(b) for a, b in zip(left, right)):
            continue
        h, j, k = (chain.H[chain.x0[a], chain.x1[b]] for a, b in zip(left, right))
        endpoint = 2 * second.lay.tgt(right[1]) + first.lay.src(left[1])
        partners[h].add((j, k, endpoint))

    upper, lower = record["upper"], record["lower"]
    suffix_steps = chain.n - 2
    max_score = 2 * suffix_steps
    total_score = (4 if state == 1 else 2) * suffix_steps
    blocked = {}
    for h, options in partners.items():
        outside = range(upper[h] + 1, max_score + 1) if state == 1 else range(lower[h])
        for score in outside:
            remaining = total_score - score
            masks = [0] * 4
            for j, k, endpoint in options:
                lo, hi = max(0, remaining - max_score), min(max_score, remaining)
                if state == 1:
                    lo, hi = max(lo, remaining - upper[k]), min(hi, upper[j])
                else:
                    lo, hi = max(lo, lower[j]), min(hi, remaining - lower[k])
                if lo <= hi:
                    masks[endpoint] |= ((1 << (hi - lo + 1)) - 1) << lo
            blocked[h, score] = tuple(masks)
    assert supports.keys() == step.live
    return {row: tuple(mask) for row, mask in supports.items()}, choices, blocked


IDENTITY = (1, 0, 0, 1)


@cache
def join(prefix, turn):
    result = [0] * 4
    for start, middle, end in product(range(2), repeat=3):
        weight_mask = turn[2 * middle + end]
        for score in range(3):
            if weight_mask & (1 << score):
                result[2 * start + end] |= prefix[2 * start + middle] << score
    return tuple(result)


def check_short_suffixes(step, supports, choices, state):
    """Track both actual partner ports for every port-matched focal path of length at most 3."""
    checked = 0
    for initial_focal in range(2):
        start = {
            (i, j, i, j, 0) for i, j in product(range(2), repeat=2)
            if initial_focal + i + j == state
        }
        paths = [(initial_focal, IDENTITY, start)]
        for _ in range(3):
            following = []
            for focal_port, mask, pair_walks in paths:
                for row in step.live:
                    if step.lay.src(row) != focal_port:
                        continue
                    end = step.lay.tgt(row)
                    new_mask = join(mask, supports[row])
                    actual = {
                        (start1, start2, after1, after2, total + score)
                        for start1, start2, previous1, previous2, total in pair_walks
                        for before1, before2, after1, after2, score in choices[row]
                        if (before1, before2) == (previous1, previous2)
                    }
                    projected = [0] * 4
                    for start1, _, after1, _, total in actual:
                        projected[2 * start1 + after1] |= 1 << total
                    assert tuple(projected) == new_mask
                    checked += 1
                    following.append((end, new_mask, actual))
            paths = following
    return checked


def suffixes(core, chain, child, marked, ordinary, rounding, supports):
    def grouped_rows(index, embedded_color=None):
        step = chain.F[index]
        layout = step.lay
        buckets = defaultdict(Fraction)
        slots = [k for k in layout.slots if embedded_color is None or k != chain.emb_bit]
        dimension = 7 * len(slots) + len(layout.scal)
        for row in sorted(step.live):
            if embedded_color is not None and core.bit(row, chain.emb_bit) != embedded_color:
                continue
            count = sum(core.bit(row, k) for k in slots)
            signs = sum(1 - core.bit(row, k) for k in layout.scal)
            key = layout.src(row), layout.tgt(row), step.score[row], supports[row]
            buckets[key] += marked**count * ordinary**(len(slots) - count) * 2**signs / F**dimension
        return [
            [(j, e, v, rounding(w * SCALE)) for (i, j, e, v), w in buckets.items() if i == port]
            for port in range(2)
        ]

    ordinary_steps, embedding_step = grouped_rows(2), grouped_rows(chain.te, child)
    by_opening_port = []
    for start in range(2):
        paths = {(start, 0, IDENTITY): 1}
        for index in range(2, chain.n):
            table = embedding_step if index == chain.te else ordinary_steps
            next_paths = defaultdict(int)
            for (port, score, support), weight in paths.items():
                for next_port, increment, new_support, mass in table[port]:
                    next_paths[next_port, score + increment, join(support, new_support)] += weight * mass
            paths = next_paths
        by_opening_port.append(paths)
    return by_opening_port


def extension(core, chain, headings, marked, ordinary, rounding, supports, blocked, selected):
    totals = [[0, 0], [0, 0]]
    for child in range(2):
        by_opening_port = suffixes(core, chain, child, marked, ordinary, rounding, supports)
        for output in range(2):
            for (source, middle, head), start_mass in headings[output].items():
                if head not in selected:
                    continue
                for (end, score, support), mass in by_opening_port[middle].items():
                    test = blocked.get((head, score))
                    if end == source and test is not None and not any(a & b for a, b in zip(support, test)):
                        totals[output][child] += mass * start_mass
    return [[rounding(Fraction(value, SCALE**(chain.n - 1))) for value in row] for row in totals]


def below(matrix, bound):
    (a, b), (c, d) = matrix
    return bound > max(a, d) and (bound - a) * (bound - d) > b * c


def radius_floor(matrix):
    low, high = 0, 1 + max(map(sum, matrix))
    while high - low > 1:
        midpoint = (low + high) // 2
        if below(matrix, midpoint):
            high = midpoint
        else:
            low = midpoint
    return low


def growth_floor(root, dimension):
    target = root * (F.numerator * PLACES)**dimension
    low, high = 2 * PLACES, 3 * PLACES
    while high - low > 1:
        middle = (low + high) // 2
        if SCALE * (F.denominator * middle)**dimension >= target:
            high = middle
        else:
            low = middle
    return low


def decimal(value):
    return f"{value // PLACES}.{value % PLACES:023d}"


def run(source):
    core, record = load_source(source)
    gadget = record["gadgets"]["A"]
    chain = core.Chain([(gadget["rows"], gadget["layout"])] * record["n"], record["te"],
                       record["out_bit"], record["emb_bit"])
    assert not chain.problems and chain.window_ok(record["upper"], record["lower"])[0]
    assert chain.n == 33 and chain.D == record["D"] == 1180 and len(chain.heads) == 18
    for state, selection in SELECTED.items():
        assert all(sum(h in selection for h in t) <= 1 for t in chain.htrip[state])

    X, Y = prices(record)
    matrices = core.exact_matrices(chain, record["upper"], record["lower"], X, Y, F, SCALE, TILT)
    assert matrices == record["claimed"]
    # Recompute the original main matrix with upward rounding throughout.
    ceil = core._ceil
    original_floor = core._floor
    core._floor = ceil
    try:
        old_upper = core.exact_matrices(chain, record["upper"], record["lower"], X, Y, F, SCALE, TILT)["P0"]
    finally:
        core._floor = original_floor

    data = {state: exclusions(chain, record, state) for state in SELECTED}
    checks = {state: check_short_suffixes(chain.F[2], masks, choices, state)
              for state, (masks, choices, _) in data.items()}
    gains = {}
    for name, marked, ordinary in [
        ("P0", X, 64 + Y), ("P1", X / TILT**718, 64 + Y * TILT**9),
        ("P2", X * TILT**6, 64 + Y / TILT**137),
    ]:
        rounding = original_floor if name == "P0" else ceil
        headings, _ = core._head_suffix(chain, core._tables(chain, marked, ordinary, F, SCALE, rounding))
        gains[name] = {}
        for state, (supports, _, blocked) in data.items():
            addition = extension(core, chain, headings, marked, ordinary, rounding, supports,
                                 blocked, SELECTED[state])
            gains[name][state] = addition
            for a, b in product(range(2), repeat=2):
                matrices[name][a][b] += addition[a][b]

    old_root_upper = 1 + radius_floor(old_upper)
    new_root_lower = radius_floor(matrices["P0"])
    assert old_root_upper < new_root_lower
    assert below(matrices["P1"], new_root_lower) and below(matrices["P2"], new_root_lower)
    verified, check_root, _ = core.certify(chain, matrices, F, SCALE)
    assert verified and check_root == new_root_lower
    old_cutoff = 1 + growth_floor(old_root_upper, chain.D)
    new_cutoff = growth_floor(new_root_lower, chain.D)
    assert old_cutoff < new_cutoff
    return {
        "seed": str(Fraction(record["seed"]["z"])),
        "prior_claimed_lower_bound": record["target"],
        "prior_construction_cutoff_upper": decimal(old_cutoff),
        "extended_growth_lower_bound": decimal(new_cutoff),
        "certified_cutoff_gap": f"{new_cutoff - old_cutoff}e-23",
        "dimensions_per_level": chain.D,
        "selected_heads": SELECTED,
        "short_suffixes_checked": checks,
        "compatible_head_triples": {state: len(chain.htrip[state]) for state in SELECTED},
        "matrix_scale": SCALE,
        "positive_base_upper_matrix": old_upper,
        "extension_matrices": gains,
        "extended_matrices": matrices,
        "main_normalized_radius_scaled_floor": new_root_lower,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="Extracted Linge certificate repository at 9e6632a")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Enable Python assertions")
    print(json.dumps(run(args.source.resolve()), indent=2))

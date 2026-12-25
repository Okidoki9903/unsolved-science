#!/usr/bin/env python3
"""Replay the PHYS-0001 sector-distance audit using Python's standard library.

Run python3 replay_sector_audit.py --repo /path/to/unsolved-science.
The fixture solution.json should sit next to this script. The local certificate
enumerates low-weight supports against the full stabilizer row spans, then
compares each answer with the official CLI for the original, dual, and
column-permuted controls. The two displayed witnesses intersect on qubit 14 (indices start at 0).
"""

import argparse
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def require(condition, message):
    if not condition:
        raise ValueError(message)


def mask(support):
    return sum(1 << i for i in support)


def encode(rows):
    return [mask(i for i, column in enumerate(row) if column) for row in rows]


def span(rows):
    values = {0}
    for row in rows:
        values.update([element ^ row for element in values])
    return values


def commutes(operator, rows):
    return all((operator & check).bit_count() % 2 == 0 for check in rows)


def is_connected(rows, n):
    # Two data qubits are adjacent when one of the supplied checks contains both.
    reached = 1
    while True:
        updated = reached
        for row in rows:
            if row & reached:
                updated |= row
        if updated == reached:
            return reached.bit_count() == n
        reached = updated


def certify(own, opposite, n, witness):
    stabilizers = span(own)
    word = mask(witness)
    require(commutes(word, opposite) and word not in stabilizers, "invalid logical witness")
    checked = {}
    for weight in range(1, len(witness)):
        count = 0
        for support in combinations(range(n), weight):
            trial = mask(support)
            require(not commutes(trial, opposite) or trial in stabilizers,
                    "found a logical of lower weight than the witness")
            count += 1
        checked[weight] = count
    return {"exact_distance": len(witness), "witness": witness, "lower_weights_checked": checked}


def official(repo, payload, destination):
    destination.write_text(json.dumps(payload), encoding="utf-8")
    cli = repo / "tools/unsolved.py"
    result = subprocess.run([sys.executable, str(cli), "verify", "PHYS-0001", str(destination)],
                            text=True, check=True, capture_output=True)
    report = json.loads(result.stdout)
    fields = ("distance_status", "distance_method", "distance", "d_X", "d_Z",
              "max_generator_weight", "meets_spec_targets", "k_logical_qubits")
    return {key: report[key] for key in fields if key in report}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True, help="local unsolved-science checkout")
    parser.add_argument("--payload", type=Path, default=Path(__file__).with_name("solution.json"))
    args = parser.parse_args()
    fixture = json.loads(args.payload.read_text(encoding="utf-8"))
    n = len(fixture["H_X"][0])
    require(n == 21, "unexpected number of qubits")
    x, z = (encode(fixture[key]) for key in ("H_X", "H_Z"))
    require(all(commutes(row, z) for row in x), "anticommuting checks")
    require(is_connected(x + z, n), "disconnected incidence graph")
    require(max(r.bit_count() for r in x + z) <= 6, "generator exceeds weight six")
    rank_x = len(span(x)).bit_length() - 1
    rank_z = len(span(z)).bit_length() - 1
    k = n - rank_x - rank_z
    require((rank_x, rank_z, k) == (10, 7, 4), "unexpected rank or dimension")

    witness_x, witness_z = [7, 9, 14], [14, 18]
    require((mask(witness_x) & mask(witness_z)).bit_count() % 2 == 1, "witnesses commute")
    x_result = certify(x, z, n, witness_x)
    z_result = certify(z, x, n, witness_z)
    order = witness_x + [i for i in range(n) if i not in witness_x]
    reordered = {key: [[row[i] for i in order] for row in fixture[key]] for key in ("H_X", "H_Z")}
    with TemporaryDirectory() as temp:
        path = Path(temp) / "control.json"
        data = {"n": n, "k": k, "rank_X": rank_x, "rank_Z": rank_z,
                "X_certificate": x_result, "Z_certificate": z_result,
                "official_original": official(args.repo, fixture, path),
                "official_dual": official(args.repo, {"H_X": fixture["H_Z"], "H_Z": fixture["H_X"]}, path),
                "official_column_control": official(args.repo, reordered, path)}
    print(json.dumps(data, indent=2))


if __name__ == "__main__":
    main()

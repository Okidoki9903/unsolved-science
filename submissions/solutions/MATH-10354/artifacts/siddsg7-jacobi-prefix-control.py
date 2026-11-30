"""Check a spectral-prefix negative control for the Hilbert–Pólya milestone."""

import argparse
import hashlib
from itertools import islice
import json
from pathlib import Path

TABLE_SHA256 = "3436c916a7878261ac183fd7b9448c9a4736b8bbccf1356874a6ce1788541632"
TABLE_PRECISION_UNITS = 3
UNITS = 10**9
PREFIX = 1000
COUPLING_UNITS = 1
NORM_BOUND_UNITS = 2 * COUPLING_UNITS
TAIL_START = 2000
PROBE_RANKS = (1, 100, 500, 1000, 1001, 1002)


def parse_ordinates(path):
    content = path.read_bytes()
    if hashlib.sha256(content).hexdigest() != TABLE_SHA256:
        raise ValueError("Unexpected Odlyzko table revision")
    encoded = []
    for line in islice(content.decode("ascii").splitlines(), PREFIX + 2):
        whole, fraction = line.strip().split(".")
        if len(fraction) != 9:
            raise ValueError(f"Unexpected decimal precision: {line}")
        encoded.append(int(whole) * UNITS + int(fraction))
    assert len(encoded) == PREFIX + 2 and all(a < b for a, b in zip(encoded, encoded[1:]))
    return encoded


def sturm_count(diagonal, energy):
    """Count eigenvalues below a nonspectral energy by signed leading minors."""
    previous, current, sign = 0, 1, 1
    variations = 0
    for value in diagonal:
        previous, current = current, (value - energy) * current - COUPLING_UNITS**2 * previous
        if current:
            next_sign = 1 if current > 0 else -1
            variations += next_sign != sign
            sign = next_sign
    if not current:
        raise ValueError("Endpoint must not be an eigenvalue of the finite truncation")
    return variations


def finite_checks(ordinates, power):
    diagonal = ordinates[:PREFIX] + [
        (TAIL_START + j**power) * UNITS for j in range(1, 17)
    ]
    checks = []
    for rank in PROBE_RANKS:
        center = diagonal[rank - 1]
        low_count = sturm_count(diagonal, center - NORM_BOUND_UNITS - 1)
        high_count = sturm_count(diagonal, center + NORM_BOUND_UNITS + 1)
        assert (low_count, high_count) == (rank - 1, rank)
        checks.append({"rank": rank, "center_units": center, "endpoint_counts": [low_count, high_count]})
    return checks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("odlyzko_table", type=Path)
    args = parser.parse_args()
    ordinates = parse_ordinates(args.odlyzko_table)
    proximity_bound = NORM_BOUND_UNITS + TABLE_PRECISION_UNITS
    minimum_gap = min(b - a for a, b in zip(ordinates[:PREFIX-1], ordinates[1:PREFIX]))
    assert minimum_gap > 2 * proximity_bound
    tail_lower = (TAIL_START + 1) * UNITS - NORM_BOUND_UNITS
    mismatch_1001 = tail_lower - (ordinates[PREFIX] + TABLE_PRECISION_UNITS)
    assert mismatch_1001 > 0
    print(json.dumps({
        "units_per_ordinate": UNITS,
        "matched_prefix_length": PREFIX,
        "absolute_error_upper_bound_units_using_source_accuracy": proximity_bound,
        "minimum_tabulated_prefix_gap_units": minimum_gap,
        "first_out_of_prefix_rank": PREFIX + 1,
        "minimum_mismatch_at_first_out_of_prefix_rank_units": mismatch_1001,
        "diagonal_tail_offset": TAIL_START,
        "positive_off_diagonal_coupling_units": COUPLING_UNITS,
        "independent_finite_truncation_sturm_checks": {
            "linear_tail": finite_checks(ordinates, 1),
            "quadratic_tail": finite_checks(ordinates, 2),
        },
    }, indent=2))


if __name__ == "__main__":
    main()

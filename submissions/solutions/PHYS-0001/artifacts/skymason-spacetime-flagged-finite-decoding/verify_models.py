"""Compare complete forward and backward physical signatures of flagged CSS memories.

Keep backward.py, flag_memory.py, family.py and physical_dem.py next to this
script, or make these modules available on PYTHONPATH.
"""
from argparse import ArgumentParser
from hashlib import sha256
from importlib.metadata import version
import json
from pathlib import Path

from backward import build_signatures
from family import check_matrices
from flag_memory import build, from_sparse
from physical_dem import detector_coordinates, physical_signatures


def comparison(period, basis, p, rounds):
    n, hx, hz = check_matrices(period)
    rows, geometry = from_sparse(n, hx, hz)
    circuit, flags, regular = build(rows, geometry, [], basis, 2, p, rounds=rounds)
    order = detector_coordinates(flags, regular, len(hx), rounds, basis)
    forward = physical_signatures(circuit, order, n, basis)
    backward = build_signatures(rows, geometry, basis, rounds=rounds)

    # The digest includes the detector tuple and the unreduced data tuple.
    # Sorting removes differences in enumeration order between implementations.
    digest = sha256()
    for key in sorted(forward):
        line = json.dumps(key, separators=(",", ":")).encode("ascii")
        digest.update(line + b"\n")

    forward_count = len(forward)
    missing_forward = 0
    data_only = 0
    detector_only = 0
    worst_difference = 0.0
    minimum_rate = 1.0
    maximum_rate = 0.0
    for detectors, data, rate in backward.iter_signatures(p):
        data_only += not detectors
        detector_only += not data
        forward_rate = forward.pop((detectors, data), None)
        if forward_rate is None:
            missing_forward += 1
        else:
            worst_difference = max(worst_difference, abs(rate - forward_rate))
        minimum_rate = min(minimum_rate, rate)
        maximum_rate = max(maximum_rate, rate)

    result = {
        "T": period,
        "basis": basis,
        "n": n,
        "rounds": rounds,
        "p": p,
        "retained_detector_rows": backward.ndet,
        "retained_final_data_axes": n,
        "forward_unique_physical_signatures": forward_count,
        "backward_unique_physical_signatures": len(backward.counts),
        "only_forward": len(forward),
        "only_backward": missing_forward,
        "detector_only_signatures": detector_only,
        "data_only_signatures": data_only,
        "maximum_absolute_event_rate_difference": worst_difference,
        "minimum_event_rate": minimum_rate,
        "maximum_event_rate": maximum_rate,
        "sorted_signature_sha256": digest.hexdigest(),
    }
    if forward or missing_forward or worst_difference > 1e-12:
        raise ValueError("Signature or probability mismatch: " + json.dumps(result))
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--p", type=float, default=0.001)
    parser.add_argument("--periods", type=int, nargs="+", default=[1, 10])
    parser.add_argument("--rounds", type=int, default=4)
    parser.add_argument("--bases", nargs="+", default=["X", "Z"], choices=["X", "Z"])
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()

    result = {
        "models": "forward deterministic Clifford calibration with every final physical data readout tagged vs independent backward per-location analytic transfer",
        "versions": {name: version(name) for name in ("stim", "numpy", "scipy")},
        "checks": [
            comparison(period, basis, args.p, args.rounds)
            for period in args.periods
            for basis in args.bases
        ],
    }
    report = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.write_text(report)
    else:
        print(report, end="")


if __name__ == "__main__":
    main()

"""Reproduce finite fixed-bank comparisons with the Python standard library.

From the artifact directory:

  python3 main_stats.py --cells ./grid --save-raw measured.json --output summary.json
  python3 main_stats.py --raw measured.json --output summary-replay.json

Both commands use the adjacent design.json and run_grid.py. The raw JSON
contains schema, design, cells and cells_sha256. Its cells preserve the complete
output of decoder.score_cell, including both original digests per bank,
per-shot fallback flags, and per-shot counts of incorrect logical basis bits.
The first score is primary. The second exists on the fixed LSD prefix only.

The summary lists 24 primary_comparisons, four padded_comparisons and four
descriptive primary_totals_by_p. Each row contains the two arms, their risks
and Wilson intervals, the first arm's risk minus parallel with a pointwise
Newcombe (method 10) interval, a two-sided conditional Fisher test and the
within-family Holm-adjusted p-value. Each arm includes the counts on the
identical-shot LSD prefix. Each primary failure means any incorrect logical
bit on a four-round full block. The raw bank hashes refer to the packed
selected detectors and physical terminal measurements recorded by score_cell.
"""
import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import re
from statistics import NormalDist

from run_grid import D, grid, spec


RAW_SCHEMA = "phys-0001-simultaneous-flags-measured-v1"
SUMMARY_SCHEMA = "phys-0001-simultaneous-flags-summary-v1"
Z95 = NormalDist().inv_cdf(0.975)
DIGEST_KEYS = ("detector_sha256", "raw_terminal_sha256")
COUNT_KEYS = ("shots", "failures", "wrong_logical_bits", "fallback_shots", "failures_on_fallback")
PAIR_KEYS = ("both_success", "primary_only_failure", "lsd_only_failure", "both_failure")
VERSIONS = {"stim", "ldpc", "scipy", "numpy"}
CODE_DIMENSIONS = {5: (1375, 279), 6: (1650, 334), 10: (2750, 554)}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def canonical_hash(value):
    packed = json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()
    return hashlib.sha256(packed).hexdigest()


def wilson(k, n):
    """Two-sided Wilson score interval without continuity correction."""
    p = k/n
    z2 = Z95**2
    divisor = 1+z2/n
    center = (p+z2/(2*n))/divisor
    radius = Z95*math.sqrt(p*(1-p)/n+z2/(4*n*n))/divisor
    return [0.0 if k == 0 else center-radius, 1.0 if k == n else center+radius]


def newcombe(k1, n1, k2, n2):
    """Newcombe method 10 for independent p1-p2, with Wilson component limits."""
    p1, p2 = k1/n1, k2/n2
    l1, u1 = wilson(k1, n1)
    l2, u2 = wilson(k2, n2)
    return [max(-1.0, p1-p2-math.hypot(p1-l1, u2-p2)),
            min(1.0, p1-p2+math.hypot(u1-p1, p2-l2))]


def fisher(k1, n1, k2, n2):
    """Exact probability-ordered Fisher test, including equal-probability ties."""
    failures = k1+k2
    successes = n1+n2-failures

    def mass(x):
        return math.comb(failures, x)*math.comb(successes, n1-x)

    observed = mass(k1)
    weights = (mass(x) for x in range(max(0, n1-successes), min(n1, failures)+1))
    return Fraction(sum(w for w in weights if w <= observed), math.comb(n1+n2, n1))


def adjust_holm(rows):
    largest = Fraction(0)
    for index, row in enumerate(sorted(rows, key=lambda r: r["_fisher"])):
        p = row.pop("_fisher")
        largest = max(largest, min(Fraction(1), (len(rows)-index)*p))
        row["fisher_two_sided_p"] = float(p)
        row["holm_adjusted_p"] = float(largest)
        row["holm_reject_0_05"] = largest <= Fraction(1, 20)


def resources(period, schedule):
    m = 55*period
    serial = schedule == "serial"
    cnot = 20 if serial else 10
    idle = 12 if schedule == "padded" else 0
    prep = 4 if serial else 2
    width = (11 if serial else 17)*m
    return {"n": 5*m, "checks_per_type": 2*m, "live_wires": width, "cnots_per_round": 40*m,
            "cnot_layers": cnot, "idle_only_ticks": idle, "prep_read_ticks": prep,
            "total_round_ticks": cnot+idle+prep, "data_idles_during_cnot_layers": (5*cnot-24)*m,
            "data_idles_per_round": (5*(cnot+idle+prep)-24)*m,
            "all_idles_per_round": (cnot+idle)*width-80*m+5*prep*m}


def validate_cell(cell, key, seed_set, digest_sets):
    t, basis, p, schedule = key
    require((cell["period"], cell["basis"], cell["p"], cell["schedule"]) == key,
            f"{key}: inconsistent cell identity")
    require(type(cell["period"]) is int and type(cell["rounds"]) is int and cell["rounds"] == D["rounds"],
            f"{key}: period or round count")
    n, k = CODE_DIMENSIONS[t]
    require((cell["n"], cell["k"]) == (n, k) and type(cell["k"]) is int and type(cell["n"]) is int,
            f"{key}: code dimensions")
    require(cell["resources"] == resources(t, schedule), f"{key}: physical resource counts")
    require(cell["input_detectors"] == (3*D["rounds"]+1)*110*t,
            f"{key}: decoder input detector dimension")
    for field in ("fault_columns", "input_detectors", "physical_signatures", "silent_stabilizers"):
        require(type(cell[field]) is int and cell[field] >= 0, f"{key}: invalid {field}")
    require(0 < cell["fault_columns"] <= cell["physical_signatures"]-cell["silent_stabilizers"],
            f"{key}: physical model dimensions")
    require(set(cell["versions"]) == VERSIONS and all(type(v) is str and v for v in cell["versions"].values()),
            f"{key}: missing package versions")

    seeds, shots, prefix = spec(t, basis, p, schedule)
    require(len(cell["banks"]) == len(seeds), f"{key}: bank count")
    for bank, seed in zip(cell["banks"], seeds):
        label = f"{key} seed {seed}"
        require(type(bank["seed"]) is int and bank["seed"] == seed and seed not in seed_set,
                f"{label}: unexpected or repeated seed")
        seed_set.add(seed)
        require(type(bank["shots"]) is int and bank["shots"] == shots and
                type(bank["lsd_prefix"]) is int and bank["lsd_prefix"] == prefix,
                f"{label}: fixed bank or prefix size")
        require(len(bank["wrong_bits"]) == len(bank["fallback"]) == shots, f"{label}: missing shots")
        for i, (scores, fallback) in enumerate(zip(bank["wrong_bits"], bank["fallback"])):
            require(type(fallback) is bool, f"{label} shot {i}: fallback must be boolean")
            require(type(scores) is list and len(scores) == 1+int(i < prefix) and
                    all(type(score) is int and 0 <= score <= k for score in scores),
                    f"{label} shot {i}: invalid logical scores or LSD prefix")
        for field in DIGEST_KEYS:
            digest = bank[field]
            require(type(digest) is str and re.fullmatch("[0-9a-f]{64}", digest),
                    f"{label}: invalid {field}")
            require(digest not in digest_sets[field], f"{label}: duplicated {field} across physical banks")
            digest_sets[field].add(digest)


def validated(raw):
    require(raw["schema"] == RAW_SCHEMA and raw["design"] == D, "stored design/schema differs")
    require(raw["cells_sha256"] == canonical_hash(raw["cells"]), "raw cell-set digest differs")
    expected = set(grid())
    result = {}
    seeds = set()
    digests = {key: set() for key in DIGEST_KEYS}
    profiles = {}
    for cell in raw["cells"]:
        key = (cell["period"], cell["basis"], cell["p"], cell["schedule"])
        require(key in expected and key not in result, f"extra or duplicate cell {key}")
        validate_cell(cell, key, seeds, digests)
        t, basis, _, schedule = key
        shape = tuple(cell[f] for f in ("fault_columns", "input_detectors", "physical_signatures", "silent_stabilizers"))
        profile_key = (t, basis, schedule)
        require(profiles.setdefault(profile_key, shape) == shape, f"{key}: fault-graph shape changes across p")
        result[key] = cell
    require(set(result) == expected, f"missing cells {sorted(expected-set(result))}")
    return result


def read_cells(directory):
    files = {f"T{t:02d}-{b}-{p:g}-{s}.json": (t,b,p,s) for t,b,p,s in grid()}
    found = {path.name for path in directory.glob("T*-*-*-*.json")}
    require(found == set(files), f"missing {sorted(set(files)-found)}, unexpected {sorted(found-set(files))}")
    cells = []
    for filename, key in files.items():
        cell = json.loads((directory/filename).read_text())
        require(tuple(cell[f] for f in ("period", "basis", "p", "schedule")) == key,
                f"{filename}: fields do not match filename")
        cells.append(cell)
    return {"schema": RAW_SCHEMA, "design": D, "cells": cells, "cells_sha256": canonical_hash(cells)}


def prefix_summary(counts):
    out = dict(counts)
    out["paired_shots"] = sum(counts.values())
    out["primary_failures"] = counts["primary_only_failure"]+counts["both_failure"]
    out["lsd_failures"] = counts["lsd_only_failure"]+counts["both_failure"]
    return out


def summarize_bank(bank):
    scores = bank["wrong_bits"]
    prefix = {key: 0 for key in PAIR_KEYS}
    for primary, lsd in scores[:bank["lsd_prefix"]]:
        prefix[PAIR_KEYS[int(primary > 0)+2*int(lsd > 0)]] += 1
    return {"seed": bank["seed"], "shots": bank["shots"], "failures": sum(s[0] > 0 for s in scores),
            "wrong_logical_bits": sum(s[0] for s in scores), "fallback_shots": sum(bank["fallback"]),
            "failures_on_fallback": sum(f and s[0] > 0 for f, s in zip(bank["fallback"], scores)),
            "fixed_prefix": prefix_summary(prefix), **{key: bank[key] for key in DIGEST_KEYS}}


def combine(records):
    out = {key: sum(r[key] for r in records) for key in COUNT_KEYS}
    out["risk"] = out["failures"]/out["shots"]
    out["fixed_prefix"] = prefix_summary({key: sum(r["fixed_prefix"][key] for r in records)
                                          for key in PAIR_KEYS})
    return out


def summarize_arm(cell):
    banks = [summarize_bank(b) for b in cell["banks"]]
    out = combine(banks)
    out["risk_wilson_95"] = wilson(out["failures"], out["shots"])
    out["banks"] = banks
    return out


def comparison(arms, key, first):
    t, basis, p = key
    a = arms[t, basis, p, first]
    b = arms[t, basis, p, "parallel"]
    args = a["failures"], a["shots"], b["failures"], b["shots"]
    return {"period": t, "n": CODE_DIMENSIONS[t][0], "k": CODE_DIMENSIONS[t][1],
            "basis": basis, "p": p, first: a, "parallel": b, "first_arm": first,
            "risk_difference_first_minus_parallel": a["risk"]-b["risk"],
            "risk_difference_newcombe_95": newcombe(*args), "_fisher": fisher(*args)}


def summarize(raw):
    cells = validated(raw)
    arms = {key: summarize_arm(cell) for key, cell in cells.items()}
    primary = [comparison(arms, (t,b,p), "serial") for p in D["probabilities"]
               for t in D["periods"] for b in D["bases"]]
    design = D["padded_secondary"]
    pad = [comparison(arms, (design["period"],b,p), "padded") for p in design["probabilities"]
           for b in design["bases"]]
    require((len(primary), len(pad)) == (24,4), "unexpected multiplicity family sizes")
    adjust_holm(primary)
    adjust_holm(pad)
    totals = []
    for p in D["probabilities"]:
        group = [r for r in primary if r["p"] == p]
        totals.append({"p": p, "strata": len(group), "holm_rejections": sum(r["holm_reject_0_05"] for r in group),
                       **{s: combine([r[s] for r in group]) for s in D["schedules"]}})
    shots = sum(a["shots"] for a in arms.values())
    prefixes = sum(a["fixed_prefix"]["paired_shots"] for a in arms.values())
    bank_count = sum(len(arm["banks"]) for arm in arms.values())
    return {"schema": SUMMARY_SCHEMA, "design_sha256": canonical_hash(D), "cells_sha256": raw["cells_sha256"],
            "counts": {"physical_cells": len(cells), "independent_seeded_banks": bank_count,
                       "unique_detector_hashes": bank_count, "unique_terminal_hashes": bank_count,
                       "physical_shots": shots, "primary_design_arm_shots": sum(r[s]["shots"] for r in primary for s in D["schedules"]),
                       "padded_control_only_shots": sum(r["padded"]["shots"] for r in pad),
                       "paired_lsd_prefix_shots": prefixes},
            "versions_observed": [dict(x) for x in sorted({tuple(sorted(c["versions"].items())) for c in cells.values()})],
            "contrast": "Positive difference means fewer parallel full-block failures. Intervals are pointwise.",
            "multiplicity": "Holm at 0.05 in separate 24-comparison primary and 4-comparison padded families.",
            "pooling": "Totals sum the six basis/period strata within p for descriptive reporting. The control reuses the primary parallel arm.",
            "hash_receipts": "Per-bank digests are stored sampler fingerprints. Recomputing their preimages requires rerunning the sampler.",
            "primary_comparisons": primary, "padded_comparisons": pad, "primary_totals_by_p": totals}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--cells", type=Path)
    group.add_argument("--raw", type=Path)
    parser.add_argument("--save-raw", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.raw and args.save_raw:
        parser.error("--save-raw is for --cells mode")
    raw = read_cells(args.cells) if args.cells else json.loads(args.raw.read_text())
    summary = summarize(raw)
    if args.save_raw:
        args.save_raw.write_text(json.dumps(raw, separators=(",", ":"), allow_nan=False)+"\n")
    args.output.write_text(json.dumps(summary, indent=2, allow_nan=False)+"\n")


if __name__ == "__main__":
    main()

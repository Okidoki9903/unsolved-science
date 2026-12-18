"""Determine the sharp uniform error of monotone size prediction from growth rate."""
import argparse
import csv
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
import json
import math
from pathlib import Path
from urllib.request import urlopen

import numpy as np
from scipy.optimize import linprog

REV = "edf112521f9f06bb002e60a861483ec4bf431746"
BASE = f"https://raw.githubusercontent.com/istvankleijn/pombesize/{REV}/data-raw/"
HASH = {
    "cells.csv": "c3322e726cab021eb08614d29aa7678186ad82f6d75a6085bdee898b7d90ef14",
    "cultures.csv": "41b2214a5ce41ced62f20a8ee80236fe6098588b20973e29626780bd2d360f7c",
}
FIELDS = ("volume", "surface", "length")
SEED = 20261202


def get_data(root):
    root.mkdir(parents=True, exist_ok=True)
    tables = {}
    for name, digest in HASH.items():
        p = root / name
        if not p.exists():
            with urlopen(BASE + name, timeout=35) as response:
                data = response.read()
            if sha256(data).hexdigest() != digest:
                raise ValueError("Source hash mismatch: " + name)
            p.write_bytes(data)
        if sha256(p.read_bytes()).hexdigest() != digest:
            raise ValueError("Source hash mismatch: " + name)
        with p.open(newline="") as stream:
            tables[name] = list(csv.DictReader(stream))
    cultures = {r["culture_id"]: r for r in tables["cultures.csv"]}
    cells = defaultdict(list)
    for r in tables["cells.csv"]:
        cells[r["culture_id"]].append({k: Fraction(r[k]) for k in FIELDS})
    assert len(cultures) == 25 and cells.keys() == cultures.keys() and sum(map(len, cells.values())) == 1242
    return cultures, cells


def mean_size(cells, field):
    return {k: sum(r[field] for r in records) / len(records) for k, records in cells.items()}


def pair(rates, values, ids, tol=Fraction(), absolute=False):
    """Find the strongest increasing-order violation, with exact comparisons."""
    pairs = [(a, b) for a in ids for b in ids if
             (rates[a] <= rates[b] if tol == 0 else rates[a] + tol < rates[b] - tol)]
    neutral = Fraction(0) if absolute else Fraction(1)
    def effect(key):
        a, b = key
        return values[a] - values[b] if absolute else values[a] / values[b]
    if not pairs:
        return neutral, None
    a, b = max(pairs, key=effect)
    best = effect((a, b))
    return (best, (a, b)) if best > neutral else (neutral, None)


def lp_factor(rates, values, ids):
    order = sorted(set(rates[i] for i in ids))
    index = {r: k for k, r in enumerate(order)}
    m = len(order)
    A, rhs = [], []
    for i in ids:
        y = math.log(values[i]); pos = index[rates[i]]
        for sign in (1, -1):
            row = np.zeros(m + 1)
            row[pos] = sign
            row[-1] = -1
            A.append(row)
            rhs.append(sign * y)
    for k in range(m - 1):
        row = np.zeros(m + 1)
        row[k:k + 2] = (1, -1)
        A.append(row); rhs.append(0)
    coefficients = np.zeros(m + 1)
    coefficients[-1] = 1
    out = linprog(coefficients, A_ub=A, b_ub=rhs, bounds=[(None, None)] * m + [(0, None)], method="highs")
    if not out.success:
        raise RuntimeError(out.message)
    return math.exp(out.fun)


def record_witness(witness, rates, values, cells):
    if witness is None:
        return None
    return [{"culture": k, "rate_per_hour": float(rates[k]), "mean": float(values[k]), "cells": len(cells[k])}
            for k in witness]


def analyze_group(rates, values, cells, ids):
    ratio, witness = pair(rates, values, ids)
    dp_factor = lp_factor(rates, values, ids)
    factor = math.sqrt(ratio)
    assert math.isclose(dp_factor, factor, rel_tol=1e-8)
    envelope = {i: max(values[j] for j in ids if rates[j] <= rates[i]) for i in ids}
    # The predicted value is envelope / sqrt(ratio). All inequalities below are rational.
    for i in ids:
        fit2 = envelope[i] ** 2 / ratio
        assert values[i] ** 2 / ratio <= fit2 <= values[i] ** 2 * ratio
        assert all(envelope[i] <= envelope[j] for j in ids if rates[i] <= rates[j])
    distance, w_abs = pair(rates, values, ids, absolute=True)
    uncertainty = []
    for tolerance in ("0.0005", "0.005", "0.010", "0.020"):
        r, w = pair(rates, values, ids, Fraction(tolerance))
        uncertainty.append({"rate_error_per_hour": float(tolerance), "guaranteed_lower_factor": math.sqrt(r),
                            "witness": record_witness(w, rates, values, cells)})
    return {
        "cultures": len(ids), "cells": sum(len(cells[k]) for k in ids),
        "best_symmetric_factor": factor, "squared_factor_exact": str(ratio), "lp_check_factor": dp_factor,
        "witness": record_witness(witness, rates, values, cells),
        "best_absolute_error": float(distance / 2), "absolute_witness": record_witness(w_abs, rates, values, cells),
        "rate_uncertainty": uncertainty,
        "attaining_predictions": {i: float(envelope[i]) / factor for i in ids},
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("source_dir", type=Path)
    ap.add_argument("output_dir", type=Path)
    args = ap.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)
    cultures, cells = get_data(args.source_dir)
    all_ids = sorted(cultures)
    rates = {k: Fraction(r["growth_rate"]) for k, r in cultures.items()}
    groups = {"all": all_ids, "glucose_ammonium_base": [k for k in all_ids if cultures[k]["modulation"] in
              ("glucose", "ammonium", "base medium")]}
    for modulation in ("glucose", "ammonium", "nitrogen source", "cycloheximide"):
        groups[modulation] = [k for k in all_ids if cultures[k]["modulation"] in (modulation, "base medium")]
    values = {f: mean_size(cells, f) for f in FIELDS}
    results = {g: {f: analyze_group(rates, v, cells, ids) for f, v in values.items()} for g, ids in groups.items()}

    rng = np.random.default_rng(SEED)
    train, holdout = {}, {}
    for k in all_ids:
        ix = rng.permutation(len(cells[k]))
        half = len(ix) // 2
        train[k] = [cells[k][i] for i in ix[:half]]
        holdout[k] = [cells[k][i] for i in ix[half:]]
    train_y, test_y = mean_size(train, "volume"), mean_size(holdout, "volume")
    ratio, witness = pair(rates, train_y, all_ids)
    holdout_ratio = test_y[witness[0]] / test_y[witness[1]]
    split = {
        "selection": record_witness(witness, rates, train_y, train), "selection_factor": math.sqrt(ratio),
        "heldout_same_pair": record_witness(witness, rates, test_y, holdout),
        "heldout_same_pair_lower_factor": math.sqrt(max(Fraction(1), holdout_ratio)),
    }
    (args.output_dir / "results.json").write_text(json.dumps({
        "problem_id": "BIO-10012", "source_revision": REV, "seed": SEED, "groups": results,
        "independent_linear_programs": len(results) * len(FIELDS), "within_culture_split": split,
    }, indent=2) + "\n")
    with (args.output_dir / "culture_means.csv").open("w", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(["culture_id", "modulation", "rate_per_hour", "n_cells", *["mean_" + f for f in FIELDS],
                         "attaining_nondecreasing_volume"])
        for k in sorted(all_ids, key=lambda k: rates[k]):
            writer.writerow([k, cultures[k]["modulation"], float(rates[k]), len(cells[k]),
                             *(float(values[f][k]) for f in FIELDS), results["all"]["volume"]["attaining_predictions"][k]])
    for name, items in results.items():
        r = items["volume"]
        print(name, r["best_symmetric_factor"], r["best_absolute_error"], r["witness"])
    print("Held-out witness:", split)


if __name__ == "__main__":
    main()

"""Compare the three possible trees for published, taxonomically specified protein quartets."""

import argparse
from collections import Counter
import csv
import hashlib
from itertools import product
import json
from pathlib import Path
from urllib.request import urlopen

import numpy as np
from scipy.optimize import minimize


SOURCE = "https://static-content.springer.com/esm/art%3A10.1038%2Fnature08742/MediaObjects/41586_2010_BFnature08742_MOESM270_ESM.txt"
DIGEST = "25597eb42421f6b5df4a2dacb9998ff3bb71e428c2cebbfc87530eb26f7646bc"
FOCAL = ("AarPENTA", "Arg2BIURA")
OTHERS = ("DtyMYSTACO", "SkleOST", "DmaBRANCH", "Avu3MALA")
EXTERNAL = ("Pcaudatus", "LpoXIPHOS", "ErwONYCH")
ORDERS = {"fish_louse": (0, 1, 2, 3), "other_crustacean": (0, 2, 1, 3), "external": (0, 3, 1, 2)}
STANDARD = set("ACDEFGHIKLMNPQRSTVWY")
STATES = 20


def matrix(cache):
    cache.mkdir(parents=True, exist_ok=True)
    path = cache / "regier-aa.txt"
    if not path.exists():
        with urlopen(SOURCE, timeout=40) as response:
            b = response.read()
        if hashlib.sha256(b).hexdigest() != DIGEST:
            raise ValueError("Downloaded alignment differs from the pinned version.")
        path.write_bytes(b)
    if hashlib.sha256(path.read_bytes()).hexdigest() != DIGEST:
        raise ValueError("Cached alignment checksum mismatch.")
    data = path.read_text().split("Matrix", 1)[1].split(";", 1)[0]
    rows = dict(row.split() for row in data.splitlines() if row.strip())
    assert len(rows) == 85 and {len(row) for row in rows.values()} == {13087}
    return rows


def columns(rows, labels):
    patterns = Counter()
    site_splits = []
    for pos, column in enumerate(zip(*(rows[k] for k in labels))):
        if not all(c in STANDARD for c in column):
            continue
        seen = {}
        pattern = tuple(seen.setdefault(c, len(seen)) for c in column)
        patterns[pattern] += 1
        for name, (a, b, c, d) in ORDERS.items():
            if column[a] == column[b] and column[c] == column[d] and column[a] != column[c]:
                site_splits.append((pos, name))
    keys = sorted(patterns)
    return np.array(keys), np.array([patterns[k] for k in keys]), site_splits


def joint(features, retention):
    # Terminal retention is exp(-20*t/19). Each tip conditional is uniform + e*(match-uniform).
    tip = 1/STATES + retention[:4, None, None] * features
    left, right = tip[0]*tip[1], tip[2]*tip[3]
    e = retention[4]

    def combine(l, r):
        same = np.sum(l*r, axis=1)
        independent = l.sum(axis=1)*r.sum(axis=1)/STATES
        return (e*same + (1-e)*independent)/STATES

    probability = combine(left, right)
    mid = (np.sum(left*right, axis=1) - left.sum(axis=1)*right.sum(axis=1)/STATES)/STATES
    gradients = np.column_stack((combine(features[0]*tip[1], right), combine(tip[0]*features[1], right),
                                 combine(left, features[2]*tip[3]), combine(left, tip[2]*features[3]), mid))
    return probability, gradients


def calculate_mle(patterns, counts, order):
    ordered = patterns[:, order]
    features = np.moveaxis(np.eye(STATES)[ordered] - 1/STATES, 1, 0)
    weights = counts / counts.sum()

    def objective(params):
        probability, gradient = joint(features, params)
        if np.any(probability <= 0):
            raise ArithmeticError("Site probability is outside its domain.")
        f = -np.sum(weights * np.log(probability))
        grad = -np.sum(gradient * (weights/probability)[:, None], axis=0)
        return float(f), grad

    tip_bounds = [(1e-8, 1-1e-7)]*4
    options = {"ftol": 1e-14, "gtol": 1e-9, "maxiter": 600, "maxls": 60}

    def star_objective(params):
        f, g = objective(np.r_[params, 1.0])
        return f, g[:4]

    star = minimize(star_objective, [0.65]*4, method="L-BFGS-B", jac=True, bounds=tip_bounds, options=options)
    if not star.success:
        raise RuntimeError(f"Unresolved-star fit failed: {star.message}")
    starts = ([.7, .7, .7, .7, .8], [.92, .7, .8, .65, .98], [.45, .5, .55, .6, .6], np.r_[star.x, .999])
    fits = [minimize(objective, start, method="L-BFGS-B", jac=True,
                     bounds=tip_bounds+[(1e-8, 1.0)], options=options) for start in starts]
    if not all(fit.success for fit in fits):
        raise RuntimeError("An optimizer start failed.")
    estimates = [(fit.fun, fit.x) for fit in fits]
    estimates.append((star.fun, np.r_[star.x, 1.0]))
    loss, params = min(estimates, key=lambda pair: pair[0])
    probabilities, _ = joint(features, params)
    # Independent state summation explicitly evaluates the full 20-by-20 transition per pattern.
    edges = [(1-e)*np.ones((STATES, STATES))/STATES+e*np.eye(STATES) for e in params]
    for observed, fast in zip(ordered, probabilities):
        a, b, c, d = observed
        left = edges[0][:, a]*edges[1][:, b]
        right = edges[2][:, c]*edges[3][:, d]
        slow = np.sum(left[:, None]*edges[4]*right[None, :])/STATES
        np.testing.assert_allclose(fast, slow, rtol=1e-11, atol=1e-17)
    return {"log_likelihood": -float(loss)*int(counts.sum()), "star_log_likelihood": -float(star.fun)*int(counts.sum()),
            "retention_coefficients": params.tolist(), "start_log_likelihood_spread":
                float((max(z.fun for z in fits)-min(z.fun for z in fits))*counts.sum())}


def main(cache, out):
    out.mkdir(parents=True, exist_ok=True)
    data = matrix(cache)
    output, summaries, blocks = [], [], []
    for other, external in product(OTHERS, EXTERNAL):
        labels = [*FOCAL, other, external]
        keys, counts, site_splits = columns(data, labels)
        votes = Counter(v for _, v in site_splits)
        fits = {name: calculate_mle(keys, counts, order) for name, order in ORDERS.items()}
        stars = [f["star_log_likelihood"] for f in fits.values()]
        assert max(stars)-min(stars) < 1e-5
        best = max(f["log_likelihood"] for f in fits.values())
        for name, fit in fits.items():
            output.append({"other": other, "external_reference": external, "tongue_worm_pairs_with": name,
                           "complete_sites": int(counts.sum()), "informative_split_sites": votes[name],
                           "delta_log_likelihood_below_best": best - fit["log_likelihood"], **fit})
        result = {"other": other, "external_reference": external, "complete_sites": int(counts.sum()),
                  "split_sites": dict(votes), "log_likelihoods": {a: b["log_likelihood"] for a,b in fits.items()},
                  "best_splits_within_1e-5": [a for a,b in fits.items() if best-b["log_likelihood"] < 1e-5]}
        if other == OTHERS[0] and external == EXTERNAL[0]:
            for low in range(0, len(data[FOCAL[0]]), 250):
                high = min(low+250, len(data[FOCAL[0]]))
                removed = Counter(v for i,v in site_splits if low <= i < high)
                remaining = {k: votes[k]-removed[k] for k in ORDERS}
                margin = remaining["fish_louse"] - max(remaining["other_crustacean"], remaining["external"])
                blocks.append({"start_column_1_based": low+1, "end_column_inclusive": high,
                               "fish_louse_margin_after_deletion": margin, **remaining})
            result["leave_block_out_fish_louse_margin_range"] = [
                min(b["fish_louse_margin_after_deletion"] for b in blocks),
                max(b["fish_louse_margin_after_deletion"] for b in blocks)]
        summaries.append(result)
    for name, rows in (("quartets.csv", output), ("primary-blocks.csv", blocks)):
        with (out/name).open("w", newline="") as stream:
            writer = csv.DictWriter(stream, fieldnames=rows[0].keys(), lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
    (out/"quartet-results.json").write_text(json.dumps({"model": "symmetric 20-state, separate five-edge fits",
        "quartets": summaries, "max_optimization_start_log_likelihood_spread":
            max(r["start_log_likelihood_spread"] for r in output)}, indent=2, allow_nan=False)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    main(args.cache, args.out)

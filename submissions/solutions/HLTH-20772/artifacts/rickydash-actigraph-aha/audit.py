"""Validate the incremental contribution of a wrist measure to same-session AHA."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

import numpy as np
import openpyxl

SHA = "0813b9efe6e85e0ea7a15782077745579451ea91b51b8236085665cd93f232b9"
URL = "https://zenodo.org/records/4061996/files/Raw%20data_Actigraph_Beani%20et%20al.xlsx"
SEED = 20772
DRAWS = 4999


def obtain(path, fetch):
    if fetch and not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=path.parent) as temp:
            candidate = Path(temp) / "actigraph.xlsx"
            subprocess.run(["curl", "-fsSL", "--retry", "3", URL, "-o", str(candidate)], check=True)
            if hashlib.sha256(candidate.read_bytes()).hexdigest() != SHA:
                raise ValueError("Unexpected archive file")
            candidate.replace(path)
    if hashlib.sha256(path.read_bytes()).hexdigest() != SHA:
        raise ValueError("Input does not match Zenodo 4061996")


def read(path):
    book = openpyxl.load_workbook(path, read_only=True, data_only=True)
    rows = iter(book["Foglio1"].values)
    headings = next(rows)
    assert headings[:3] == ("N.", "1: TD, 2: UCP", "Age")
    assert headings[6:8] == ("MACS", "AHA clinical score") and "epoch 1 sec" in headings[8]
    data = list(rows)
    book.close()
    affected = [r for r in data if r[1] == 2]
    assert len(data) == 100 and len(affected) == 50
    assert len(set(r[0] for r in affected)) == len(affected)
    age, macs, score, asymmetry = np.array([[r[2], int(r[6]), r[7], r[8]] for r in affected], float).T
    assert np.isfinite([age, macs, score, asymmetry]).all() and set(macs) == {1, 2, 3}
    td = [r for r in data if r[1] == 1]
    return age, macs, score, asymmetry, td


def designs(age, macs, asymmetry):
    baseline = np.column_stack((np.ones(len(age)), age, macs == 2, macs == 3))
    return baseline, np.column_stack((baseline, asymmetry))


def holdout(X, y):
    residuals = []
    for i in range(len(y)):
        others = np.arange(len(y)) != i
        beta, _, rank, _ = np.linalg.lstsq(X[others], y[others], rcond=None)
        if rank != X.shape[1]:
            raise ValueError("Rank-deficient held-out fit")
        residuals.append(y[i] - X[i] @ beta)
    return np.array(residuals)


def metrics(errors):
    absolute = abs(errors)
    return {"rmse": np.sqrt(np.mean(errors**2)), "mae": np.mean(absolute),
            "median_absolute": np.median(absolute), "within_5": int(np.sum(absolute <= 5)),
            "within_10": int(np.sum(absolute <= 10)), "signed_observed_minus_predicted": np.mean(errors)}


def comparison(base_errors, added_errors):
    b, a = metrics(base_errors), metrics(added_errors)
    return {"n": len(base_errors), "clinical": b, "clinical_plus_asymmetry": a,
            "rmse_gain": b["rmse"] - a["rmse"], "relative_rmse_gain_pct": 100 * (1 - a["rmse"] / b["rmse"]),
            "mae_gain": b["mae"] - a["mae"], "people_lower_absolute_error": int(sum(abs(added_errors) < abs(base_errors)))}


def weighted_leave_person_out(X, y, weights):
    # Remove every copy of the held-out original individual from a bootstrap fit.
    positive = weights > 0
    Z, z, w = X[positive], y[positive], weights[positive]
    gram = Z.T @ (w[:, None] * Z)
    beta = np.linalg.solve(gram, Z.T @ (w * z))
    leverages = w * np.einsum("ij,ji->i", Z, np.linalg.solve(gram, Z.T))
    if np.any(1 - leverages < 1e-8):
        raise ValueError("Bootstrap sample cannot support held-out design")
    return (z - Z @ beta) / (1 - leverages), w


def bootstrap(base, added, y, macs):
    strata = [np.flatnonzero(macs == level) for level in (1, 2, 3)]
    rng = np.random.default_rng(SEED)
    results = []
    for _ in range(DRAWS):
        indices = np.concatenate([rng.choice(s, size=len(s), replace=True) for s in strata])
        weights = np.bincount(indices, minlength=len(y))
        b, w = weighted_leave_person_out(base, y, weights)
        a, _ = weighted_leave_person_out(added, y, weights)
        rb, ra = [np.sqrt(np.average(e**2, weights=w)) for e in (b, a)]
        results.append((rb - ra, 100 * (1 - ra/rb), np.average(abs(b) - abs(a), weights=w)))
    return {key: np.quantile(np.array(results)[:, i], [0.025, 0.975]).tolist()
            for i, key in enumerate(("rmse_gain", "relative_rmse_gain_pct", "mae_gain"))}


def analyze(path):
    age, macs, y, ai, td = read(path)
    base, added = designs(age, macs, ai)
    eb, ea = holdout(base, y), holdout(added, y)
    under = age < 18
    deltas = []
    for i in range(len(y)):
        keep = np.arange(len(y)) != i
        c = comparison(holdout(base[keep], y[keep]), holdout(added[keep], y[keep]))
        deltas.append(c["rmse_gain"])
    return {
        "source_sha256": SHA, "n_affected": len(y), "n_typical_excluded": len(td),
        "age_range_years": [min(age), max(age)], "aha_range_affected": [min(y), max(y)],
        "distinct_aha_in_typical": sorted({r[7] for r in td}),
        "cohort_pearson": {"affected": np.corrcoef(ai, y)[0,1],
            "including_typical": np.corrcoef(np.r_[ai,[r[8] for r in td]], np.r_[y,[r[7] for r in td]])[0,1]},
        "heldout": comparison(eb, ea),
        "by_macs_full_training": {str(i): comparison(eb[macs == i], ea[macs == i]) for i in (1, 2, 3)},
        "under_18_within_subset": comparison(holdout(base[under],y[under]), holdout(added[under],y[under])),
        "omit_one_full_rerun_rmse_gain_range": [min(deltas),max(deltas)],
        "bootstrap": {"draws": DRAWS, "seed": SEED, "stratified_refit_95pct": bootstrap(base, added, y, macs)},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workbook", type=Path)
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("--out", type=Path, default=Path("result.json"))
    args = parser.parse_args()
    obtain(args.workbook, args.fetch)
    args.out.write_text(json.dumps(analyze(args.workbook), indent=2, allow_nan=False) + "\n")

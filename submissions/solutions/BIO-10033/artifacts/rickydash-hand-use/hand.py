"""Aggregate longitudinal hand preference predictions, holding out each enrollment wave."""

import argparse
import csv
from hashlib import file_digest
import json
from pathlib import Path

import numpy as np


INFANT = "InfantHandPreferencePredicts5yrLang.dat"
TODDLER = "ToddlerHandPreferencePredicts5yrLang.csv"
DICTIONARY = "InfantHandPreferencePredicts5yrLang.inp"
PINS = {
    INFANT: (
        "wb564",
        "fc667e482213c1f93fafd72d76bd857446df582bfd5863c1409bfec361e277ff",
    ),
    TODDLER: (
        "9ydpc",
        "ee85b10b2ef3919e3fdaa7a29d241a5b1850211c2cdfca25ccbf29e01c36a2c8",
    ),
    DICTIONARY: (
        "ew9s6",
        "b0324b8369c42b596a9ee80036b1d621f21256226524833fab216df2bf3138c8",
    ),
}
BOOT_SEED = 1003301
PERM_SEED = 1003302
TRIALS = 10000


def index_value(raw):
    if raw.strip() in {"", "*", "NA", "."}:
        return np.nan
    x = float(raw)
    if x == -999:
        return np.nan
    if not -1 <= x <= 1:
        raise ValueError("Index outside the published scale")
    return x


def read_hand(root):
    for name, (_, digest) in PINS.items():
        with (root / name).open("rb") as source:
            if file_digest(source, "sha256").hexdigest() != digest:
                raise ValueError(f"Source bytes changed: {name}")
    # Read only the identifier, enrollment wave and published hand-index fields.
    infants = {}
    with (root / INFANT).open(newline="") as source:
        for r in csv.reader(source):
            child = int(r[0])
            if child in infants or len(r) != 16:
                raise ValueError("Infant identifier or column count mismatch")
            infants[child] = (int(r[4]), [index_value(x) for x in r[5:14]])
    toddlers = {}
    with (root / TODDLER).open(encoding="utf-8-sig", newline="") as source:
        reader = csv.DictReader(source)
        reader.fieldnames = [name.strip() for name in reader.fieldnames]
        for r in reader:
            child = int(r["ID"])
            if child in toddlers:
                raise ValueError("Duplicate toddler identifier")
            toddlers[child] = [index_value(r[f"Hi{a}"]) for a in range(18, 25)]
    if infants.keys() != toddlers.keys():
        raise ValueError("The source identifier sets differ")
    ids = sorted(infants)
    return (
        np.array([infants[i][0] for i in ids]),
        np.array([infants[i][1] for i in ids]),
        np.array([toddlers[i] for i in ids]),
    )


def visit_mean(months, minimum):
    n = np.isfinite(months).sum(axis=1)
    return np.divide(
        np.nansum(months, axis=1), n, where=n >= minimum, out=np.full(len(n), np.nan)
    )


def rms(y, pred):
    return float(np.sqrt(np.mean((y - pred) ** 2)))


def prediction_summary(wave, x, y):
    models = {
        "training_mean": np.zeros_like(y),
        "carry_forward": x.copy(),
        "linear": np.zeros_like(y),
    }
    folds = []
    for w in np.unique(wave):
        test = wave == w
        a, b = x[~test], y[~test]
        slope = np.dot(a - a.mean(), b - b.mean()) / np.sum((a - a.mean()) ** 2)
        intercept = b.mean() - slope * a.mean()
        models["training_mean"][test] = b.mean()
        models["linear"][test] = intercept + slope * x[test]
        folds.append(
            {
                "wave": int(w),
                "children": int(test.sum()),
                "training_slope": float(slope),
                "training_intercept": float(intercept),
                "rmse": {k: rms(y[test], p[test]) for k, p in models.items()},
            }
        )
    scores = {
        k: {"rmse": rms(y, p), "mae": float(np.abs(y - p).mean())}
        for k, p in models.items()
    }
    scored = y != 0
    right = y > 0
    direction = {}
    for label, pred in {
        "always_right": np.ones_like(y),
        "carry_forward": x,
        "linear": models["linear"],
    }.items():
        positive = pred > 0
        r = float(positive[scored & right].mean())
        l = float((~positive[scored & ~right]).mean())
        direction[label] = {
            "accuracy": float((positive[scored] == right[scored]).mean()),
            "balanced_accuracy": (r + l) / 2,
            "right_recall": r,
            "left_recall": l,
        }
    return {
        "children": len(x),
        "early_mean": float(x.mean()),
        "later_mean": float(y.mean()),
        "correlation": float(np.corrcoef(x, y)[0, 1]),
        "folds": folds,
        "pooled": scores,
        "gain": scores["training_mean"]["rmse"] - scores["linear"]["rmse"],
        "equal_wave_gain": float(
            np.mean([s["rmse"]["training_mean"] - s["rmse"]["linear"] for s in folds])
        ),
        "direction_counts": {
            "right": int(right.sum()),
            "left": int((y < 0).sum()),
            "ties": int((y == 0).sum()),
        },
        "direction": direction,
    }


def resamples(wave, x, y, mode, draws=TRIALS):
    # Sufficient statistics per test wave and resampling draw; training totals
    # always omit the entire test wave. The count is the first column.
    rng = np.random.default_rng(BOOT_SEED if mode == "bootstrap" else PERM_SEED)
    stats = []
    for w in np.unique(wave):
        a, b = x[wave == w], y[wave == w]
        n = len(a)
        if mode == "bootstrap":
            counts = rng.multinomial(n, np.full(n, 1 / n), size=draws)
            matrices = np.column_stack([np.ones(n), a, b, a * a, b * b, a * b])
            stats.append(counts @ matrices)
        elif mode == "permutation":
            order = np.argsort(rng.random((draws, n)), axis=1)
            totals = np.array([n, a.sum(), b.sum(), a @ a, b @ b, a @ b])
            permuted = np.broadcast_to(totals, (draws, 6)).copy()
            permuted[:, 5] = a[order] @ b
            stats.append(permuted)
        else:
            raise ValueError("Unknown resampling method")
    waves = np.array(stats)
    overall = waves.sum(axis=0)
    baseline_sse, model_sse = np.zeros(draws), np.zeros(draws)
    for fold in waves:
        n, sx, sy, sxx, syy, sxy = (overall - fold).T
        slope = (sxy - sx * sy / n) / (sxx - sx * sx / n)
        intercept = sy / n - slope * sx / n
        ntest, sumx, sumy, sumxx, sumyy, sumxy = fold.T
        mu = sy / n
        baseline_sse += sumyy - 2 * mu * sumy + ntest * mu * mu
        model_sse += (
            sumyy
            + ntest * intercept**2
            + slope**2 * sumxx
            - 2 * intercept * sumy
            - 2 * slope * sumxy
            + 2 * intercept * slope * sumx
        )
    return np.sqrt(baseline_sse / len(x)), np.sqrt(model_sse / len(x))


def interval(values):
    return np.quantile(values, [0.025, 0.975]).tolist()


def analyze(root):
    w, infant, toddler = read_hand(root)
    x, y = visit_mean(infant, 6), visit_mean(toddler, 4)
    included = np.isfinite(x) & np.isfinite(y)
    wave = w[included]
    x, y = x[included], y[included]
    primary = prediction_summary(wave, x, y)
    b, m = resamples(wave, x, y, "bootstrap")
    pbase, pmodel = resamples(wave, x, y, "permutation")
    primary["bootstrap95"] = {
        "gain": interval(b - m),
        "linear_rmse": interval(m),
        "baseline_rmse": interval(b),
    }
    exceed = int(np.sum(pbase - pmodel >= primary["gain"] - 1e-12))
    primary["permutation"] = {
        "repetitions": TRIALS,
        "at_least_observed": exceed,
        "p_upper_plus_one": (exceed + 1) / (TRIALS + 1),
    }
    windows = {}
    for start in (0, 3, 6):
        a = visit_mean(infant[:, start : start + 3], 2)[included]
        ok = np.isfinite(a)
        windows[f"{start + 6}-{start + 8}"] = prediction_summary(wave[ok], a[ok], y[ok])
    old, near, late = [
        visit_mean(z, 2) for z in [infant[:, 6:9], toddler[:, :3], toddler[:, 4:7]]
    ]
    common = included & np.isfinite(old) & np.isfinite(near) & np.isfinite(late)
    w2 = w[common]
    older = old[common]
    recent = near[common]
    end = late[common]
    _, m1 = resamples(w2, older, end, "bootstrap")
    _, m2 = resamples(w2, recent, end, "bootstrap")
    prior = prediction_summary(w2, older, end)
    current = prediction_summary(w2, recent, end)
    return dict(
        source_children=len(w),
        infant_visits=int(np.isfinite(infant).sum()),
        toddler_visits=int(np.isfinite(toddler).sum()),
        completeness={
            "infant": {
                str(i): int(np.sum(np.isfinite(infant).sum(axis=1) == i))
                for i in np.unique(np.isfinite(infant).sum(axis=1))
            },
            "toddler": {
                str(i): int(np.sum(np.isfinite(toddler).sum(axis=1) == i))
                for i in np.unique(np.isfinite(toddler).sum(axis=1))
            },
        },
        primary=primary,
        infant_windows=windows,
        common_late_prediction={
            "children": int(common.sum()),
            "months12_14": prior,
            "months18_20": current,
            "rmse_difference": prior["pooled"]["linear"]["rmse"]
            - current["pooled"]["linear"]["rmse"],
            "difference_bootstrap95": interval(m1 - m2),
        },
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("results", type=Path)
    args = parser.parse_args()
    args.results.mkdir(parents=True, exist_ok=True)
    (args.results / "results.json").write_text(
        json.dumps(analyze(args.source), indent=2, allow_nan=False) + "\n"
    )

"""Surface opening count versus width of photographed Paleodictyon traces."""

import argparse
import csv
from hashlib import file_digest
import json
from pathlib import Path
import re
import xml.etree.ElementTree as ET

import numpy as np
from scipy.optimize import minimize_scalar


PINS = {
    "measurements.csv": "fd0c8365f233a9984f27465733c1f260ec194f66e6aa84859997f855c589c2f8",
    "original.xml": "9ec2192d3f20cdf6c16d8a104bb0a784696fce493a5f9770e322334ef882618e",
    "ccz.xml": "8305d71efe153cedb19174d68b3f0614170d2799778cbcc9aedf6bfa31d5bf6a",
}
STATIONS = [4, 8, 12, 14]
SHAPES = [1, 2]
SLOPES = {"constant": 0.0, "linear_size": 1.0, "area": 2.0, "free": None}
DRAWS = 10000


def read_data(root):
    for name, sha in PINS.items():
        with (root / name).open("rb") as f:
            if file_digest(f, "sha256").hexdigest() != sha:
                raise ValueError(f"Source changed: {name}")
    rows = []
    with (root / "measurements.csv").open(encoding="utf-8-sig", newline="") as f:
        for r in csv.DictReader(f, delimiter=";"):
            site = int(r["Station"])
            sh = int(r["Morphotype"])
            m = re.fullmatch(r"(\d+)_IMG_(\d+)(?:_\d+(?:\.\d+)?)?", r["Image ID"])
            if not m or int(m[1]) != site:
                raise ValueError("Unrecognized source image label")
            width = float(r["Mesh size (cm)"])
            count = int(r["Number of openings"])
            if sh not in SHAPES or site not in STATIONS or min(width, count) <= 0:
                raise ValueError("Invalid measurement")
            rows.append((site, sh, int(m[2]), width, count, float(r["O/S"])))
    return np.array(rows)


def sufficient(x, y):
    return np.column_stack([np.ones(len(x)), x, y, x * x, x * y, y * y])


def grouped(rows, method, seed, draws):
    rng = np.random.default_rng(seed)
    size = 1 if method == "original" else draws
    total = np.empty((size, len(STATIONS), len(SHAPES), 6))
    nblocks = {}
    for si, s in enumerate(STATIONS):
        local = rows[rows[:, 0] == s]
        x, y = np.log(local[:, 3]), np.log(local[:, 4])
        base = sufficient(x, y)
        if method in ("original", "trace"):
            for ci, c in enumerate(SHAPES):
                select = base[local[:, 1] == c]
                n = len(select)
                if method == "original":
                    total[0, si, ci] = select.sum(axis=0)
                else:
                    weights = rng.multinomial(n, np.full(n, 1 / n), size=draws)
                    total[:, si, ci] = weights @ select
        else:
            labels = (local[:, 2].astype(int) - 1) // int(method)
            ids, groups = np.unique(labels, return_inverse=True)
            nblocks[str(s)] = len(ids)
            block = np.zeros((len(ids), 2, 6))
            np.add.at(block, (groups, local[:, 1].astype(int) - 1), base)
            w = rng.multinomial(len(ids), np.full(len(ids), 1 / len(ids)), size=draws)
            total[:, si] = np.einsum("db,bck->dck", w, block)
    ok = np.all(total[:, :, :, 0] > 0, axis=(1, 2))
    return total[ok], nblocks, int((~ok).sum())


def moments(data):
    counts = data[:, :, :, 0]
    means = data[:, :, :, 1:] / counts[:, :, :, None]
    mx, my, xx, xy, yy = np.moveaxis(means, -1, 0)
    return counts, mx, my, xx - mx * mx, xy - mx * my, yy - my * my


def analyze_stats(data):
    n, mx, my, vx, cv, vy = moments(data)
    pooled = (n * cv).sum(axis=(1, 2)) / (n * vx).sum(axis=(1, 2))
    balanced = cv.sum(axis=(1, 2)) / vx.sum(axis=(1, 2))
    per_shape = (n * cv).sum(axis=1) / (n * vx).sum(axis=1)
    per_station = (n * cv).sum(axis=2) / (n * vx).sum(axis=2)
    fitted_slopes = []
    testing = {k: [] for k in SLOPES}
    for i in range(len(STATIONS)):
        train = np.arange(len(STATIONS)) != i
        learned = cv[:, train, :].sum(axis=(1, 2)) / vx[:, train, :].sum(axis=(1, 2))
        fitted_slopes.append(learned)
        for model, coef in SLOPES.items():
            beta = learned[:, None] if coef is None else np.full((len(data), 1), coef)
            intercept = (my[:, train, :] - beta[:, :, None] * mx[:, train, :]).mean(
                axis=1
            )
            bias = my[:, i, :] - intercept - beta * mx[:, i, :]
            mse = (
                vy[:, i, :]
                - 2 * beta * cv[:, i, :]
                + beta * beta * vx[:, i, :]
                + bias * bias
            )
            testing[model].append(
                (n[:, i, :] * mse).sum(axis=1) / n[:, i, :].sum(axis=1)
            )
    station_n = n.sum(axis=2)
    station_mse = {k: np.array(v).T for k, v in testing.items()}
    heldout = {k: np.sqrt(v.mean(axis=1)) for k, v in station_mse.items()}
    specimen = {
        k: np.sqrt((v * station_n).sum(axis=1) / station_n.sum(axis=1))
        for k, v in station_mse.items()
    }
    return {
        "pooled": pooled,
        "balanced": balanced,
        "per_shape": per_shape,
        "per_station": per_station,
        "training_slopes": np.array(fitted_slopes).T,
        "heldout": heldout,
        "specimen_weighted": specimen,
        "station_rmse": {k: np.sqrt(mat) for k, mat in station_mse.items()},
        "area_minus_free": heldout["area"] - heldout["free"],
    }


def materialize(d):
    return {
        k: (materialize(v) if isinstance(v, dict) else v[0].tolist())
        for k, v in d.items()
    }


def finite_lattices(rows):
    selected = rows[rows[:, 1] == 1]
    x, y = np.log(selected[:, 3]), np.log(selected[:, 4])
    site = selected[:, 0]
    folds = []
    for hold in STATIONS:
        training = [s for s in STATIONS if s != hold]
        wt = np.sum(
            [np.where(site == s, 1 / np.sum(site == s), 0.0) for s in training], axis=0
        )

        def lattice(log_spacing, center):
            k = np.exp(x - log_spacing) / 2
            return np.log(3 * k * (k + 1) + center)

        xv = []
        cv = []
        xm = []
        ym = []
        for s in training:
            keep = site == s
            xx = x[keep]
            yy = y[keep]
            xm.append(xx.mean())
            ym.append(yy.mean())
            xv.append(np.var(xx))
            cv.append(np.mean((xx - xx.mean()) * (yy - yy.mean())))
        slope = sum(cv) / sum(xv)
        alpha = np.mean(ym) - slope * np.mean(xm)
        mask = site == hold
        f = {
            "station": hold,
            "traces": int(mask.sum()),
            "free_pm1": float(
                np.sqrt(np.mean((y[mask] - alpha - slope * x[mask]) ** 2))
            ),
        }
        for label, beta in [("linear_pm1", 1), ("area_pm1", 2)]:
            intercept = np.mean(ym) - beta * np.mean(xm)
            f[label] = float(
                np.sqrt(np.mean((y[mask] - intercept - beta * x[mask]) ** 2))
            )
        for center in (0, 1):

            def loss(logd):
                return float(wt @ (y - lattice(logd, center)) ** 2)

            opt = minimize_scalar(
                loss,
                bounds=(np.log(1e-4), np.log(100)),
                method="bounded",
                options={"xatol": 1e-12},
            )
            if not opt.success:
                raise ArithmeticError("Spacing estimation failed")
            f[f"lattice_center_{center}"] = float(
                np.sqrt(np.mean((y[mask] - lattice(opt.x, center)[mask]) ** 2))
            )
            f[f"training_spacing_cm_center_{center}"] = float(np.exp(opt.x))
        folds.append(f)
    keys = [
        "free_pm1",
        "linear_pm1",
        "area_pm1",
        "lattice_center_0",
        "lattice_center_1",
    ]
    return {
        "folds": folds,
        "equal_station_rmse": {
            k: float(np.sqrt(np.mean([r[k] ** 2 for r in folds]))) for k in keys
        },
    }


def paper_context(root):
    doc = ET.parse(root / "original.xml")
    tab = next(t for t in doc.iter("table-wrap") if t.findtext("label") == "Table 1")
    stations = []
    for tr in tab.findall(".//tbody/tr"):
        v = ["".join(c.itertext()).strip() for c in tr]
        stations.append(
            {
                "station": int(v[0]),
                "photos": int(v[5]),
                "area_m2": int(v[6]),
                "traces": int(v[7]),
            }
        )
    other = ET.parse(root / "ccz.xml")
    body = " ".join(
        " ".join("".join(p.itertext()).split()) for p in other.findall(".//body//p")
    )
    match = re.search(
        r"maximum dimension\) of the Paleodictyon nodosum patterns was (\d+) mm ± (\d+) mm SD \(n = (\d+)\)",
        body,
    )
    if match is None:
        raise ValueError("Published geographic comparison unavailable")
    avg, sd, n = map(int, match.groups())
    return {
        "survey_stations": stations,
        "ccz_max_dimension_mm_mean": avg,
        "ccz_max_dimension_mm_sd": sd,
        "ccz_measured_complete_patterns": n,
        "comparison": "Reported maximum dimension in the Clarion–Clipperton Zone; Aleutian width averages the maximum and minimum.",
    }


def run(root):
    r = read_data(root)
    data, _, _ = grouped(r, "original", 0, 1)
    results = {
        "source_traces": len(r),
        "distinct_photos": len(set(map(tuple, r[:, [0, 2]].tolist()))),
        "class_counts": {str(c): int((r[:, 1] == c).sum()) for c in SHAPES},
        "ratio_max_abs_source_discrepancy": float(
            np.max(abs(r[:, 4] / r[:, 3] - r[:, 5]))
        ),
        "primary": materialize(analyze_stats(data)),
        "bootstrap": {},
        "finite_pm1": finite_lattices(r),
        "context": paper_context(root),
    }
    for k, method in enumerate(["trace", "50", "100"]):
        draws, nblocks, rejected = grouped(r, method, 10062 + k, DRAWS)
        rr = analyze_stats(draws)
        results["bootstrap"][method] = {
            "accepted": len(draws),
            "rejected_missing_stratum": rejected,
            "occupied_blocks": nblocks,
            "slope95": np.quantile(rr["pooled"], [0.025, 0.975]).tolist(),
            "shape_slope95": np.quantile(
                rr["per_shape"], [0.025, 0.975], axis=0
            ).T.tolist(),
            "difference95": np.quantile(rr["area_minus_free"], [0.025, 0.975]).tolist(),
        }
    n, _, _, width_variance, _, _ = moments(data)
    log_sd = float(np.sqrt((n * width_variance).sum() / n.sum()))
    reliability = results["primary"]["pooled"] / 2
    results["posthoc_width_error"] = {
        "log_width_sd": log_sd,
        "reliability_for_true_slope_two": reliability,
        "required_log_width_error_sd": log_sd * float(np.sqrt(1 - reliability)),
        "assumption": "Independent additive classical error in log width. No replicate measurement precision is supplied.",
    }
    return results


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    (a.out / "results.json").write_text(
        json.dumps(run(a.source), indent=2, allow_nan=False) + "\n"
    )

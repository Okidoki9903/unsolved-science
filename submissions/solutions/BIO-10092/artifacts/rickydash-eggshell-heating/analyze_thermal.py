#!/usr/bin/env python3
"""Paired-control and held-out transport test on original measured bird eggs."""

from pathlib import Path
import argparse, gzip, hashlib, importlib.metadata, json, sys
import numpy as np
import pandas as pd

SEED = 20261202
MODELS = {
    "intercept_only": ["intercept"],
    "mass_only": ["intercept", "mass"],
    "brightness": ["intercept", "mass", "brightness"],
    "brightness_colour": ["intercept", "mass", "brightness", "colour"],
    "colour_class_only": [
        "intercept",
        "class_blue",
        "class_darkbrown",
        "class_lightbrown",
    ],
    "colour_class": [
        "intercept",
        "mass",
        "class_blue",
        "class_darkbrown",
        "class_lightbrown",
    ],
    "colour_class_brightness": [
        "intercept",
        "mass",
        "class_blue",
        "class_darkbrown",
        "class_lightbrown",
        "brightness",
    ],
}
CLASSES = ["white", "blue", "lightbrown", "darkbrown"]


def sha(p):
    with Path(p).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def save(p, x):
    p.write_text(json.dumps(x, indent=2, allow_nan=False) + "\n")


def matrix(d, features):
    cols = []
    for f in features:
        if f == "intercept":
            cols.append(np.ones(len(d)))
        elif f.startswith("class_"):
            cols.append((d["eggshell.color"].to_numpy() == f[6:]).astype(float))
        else:
            cols.append(d[f].to_numpy(float))
    return np.column_stack(cols)


def fit(x, y):
    b, _, rank, _ = np.linalg.lstsq(x, y, rcond=None)
    assert rank == x.shape[1]
    return b


def metrics(y, p):
    residual = y - p
    return {
        "n": len(y),
        "rmse": float(np.sqrt(np.mean(residual**2))),
        "mae": float(np.mean(np.abs(residual))),
        "bias_prediction_minus_observed": float(np.mean(p - y)),
    }


def interval(x):
    return [float(y) for y in np.quantile(x, [0.025, 0.975])]


def recenter_white(y, classes):
    w = classes == "white"
    assert w.any()
    return y - y[w].mean()


def strata(classes):
    return [np.flatnonzero(classes == c) for c in CLASSES]


def resample(rng, groups):
    return np.concatenate([rng.choice(g, len(g), replace=True) for g in groups])


def main():
    root = Path(__file__).resolve().parent
    ap = argparse.ArgumentParser()
    ap.add_argument("--input-dir", type=Path, default=root / "input")
    ap.add_argument("--out", type=Path, default=root / "results")
    ap.add_argument("--bootstrap", type=int, default=5000)
    a = ap.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    d = pd.read_excel(a.input_dir / "Dataset4.xlsx", sheet_name="temperature")
    core = pd.read_csv(a.input_dir / "Dataset6.csv")
    assert (
        len(d) == 186
        and d.id.nunique() == 138
        and not d.duplicated(["id", "trial"]).any()
    )
    sun = (
        d[(d.species == "chicken") & (d.trial == "incubation")]
        .set_index("id")
        .sort_index()
    )
    dark = (
        d[(d.species == "chicken") & (d.trial == "darkroom")]
        .set_index("id")
        .sort_index()
    )
    test = (
        d[(d.species == "chicken") & (d.trial == "ambient")]
        .sort_values("id")
        .reset_index(drop=True)
    )
    assert sun.index.equals(dark.index) and len(sun) == 48 and len(test) == 44
    assert not set(sun.index) & set(test.id)
    assert np.array_equal(
        sun[["mass", "colour", "brightness"]].to_numpy(),
        dark[["mass", "colour", "brightness"]].to_numpy(),
    )
    assert sun["eggshell.color"].equals(dark["eggshell.color"])
    train = sun.reset_index()
    train["sun_temp_diff"] = sun["temp.diff"].to_numpy()
    train["dark_temp_diff"] = dark["temp.diff"].to_numpy()
    train["paired_temp_diff"] = train.sun_temp_diff - train.dark_temp_diff
    classes = train["eggshell.color"].to_numpy()
    tclasses = test["eggshell.color"].to_numpy()
    y = train.paired_temp_diff.to_numpy()
    yt = test["temp.diff"].to_numpy()
    # The published relative endpoints use the same white reference within a cohort.
    for frame, col in [
        (train, "sun_temp_diff"),
        (train, "dark_temp_diff"),
        (train, "paired_temp_diff"),
        (test, "temp.diff"),
    ]:
        assert abs(frame.loc[frame["eggshell.color"] == "white", col].mean()) < 1e-12
    coefficients = {}
    fits = {}
    predictions = test[
        ["id", "species", "eggshell.color", "mass", "brightness", "colour", "temp.diff"]
    ].copy()
    xmodels = {m: matrix(train, f) for m, f in MODELS.items()}
    tmodels = {m: matrix(test, f) for m, f in MODELS.items()}
    for m, features in MODELS.items():
        x = xmodels[m]
        b = fit(x, y)
        pred = tmodels[m] @ b
        predictions["prediction_" + m] = pred
        coefficients[m] = dict(zip(features, [float(z) for z in b]))
        fits[m] = {
            "coefficients": coefficients[m],
            "condition_number": float(np.linalg.cond(x)),
            "training_metrics": metrics(y, x @ b),
            "heldout_chicken_metrics": metrics(yt, pred),
        }
    predictions["prediction_zero_reference"] = 0.0
    fits["zero_reference"] = {
        "heldout_chicken_metrics": metrics(yt, np.zeros(len(test)))
    }
    x = xmodels["brightness"]
    direction = {}
    for label, target in [
        ("sun", train.sun_temp_diff.to_numpy()),
        ("darkroom", train.dark_temp_diff.to_numpy()),
        ("paired_sun_minus_darkroom", y),
    ]:
        b = fit(x, target)
        direction[label] = {
            "features": MODELS["brightness"],
            "coefficients": [float(z) for z in b],
        }
    assert np.allclose(
        np.array(direction["sun"]["coefficients"])
        - np.array(direction["darkroom"]["coefficients"]),
        direction["paired_sun_minus_darkroom"]["coefficients"],
        atol=1e-12,
    )
    groupmetrics = []
    for c in CLASSES:
        q = np.flatnonzero(tclasses == c)
        groupmetrics.append(
            {
                "colour_class": c,
                "n": len(q),
                "observed_mean": float(yt[q].mean()),
                "models": {
                    m: metrics(yt[q], predictions["prediction_" + m].to_numpy()[q])
                    for m in MODELS
                },
            }
        )
    # These non-chicken held-outs are an explicitly declared mass extrapolation.
    cross = []
    for sp in ["duck", "quail"]:
        td = d[(d.species == sp) & (d.trial == "ambient")].sort_values("id")
        assert len(td) == 11
        assert not set(train.id) & set(td.id)
        row = {
            "species": sp,
            "n": len(td),
            "mass_range": [float(td.mass.min()), float(td.mass.max())],
            "brightness_range": [
                float(td.brightness.min()),
                float(td.brightness.max()),
            ],
            "models": {},
        }
        for m in ["mass_only", "brightness", "brightness_colour"]:
            pred = matrix(td, MODELS[m]) @ np.array(list(coefficients[m].values()))
            row["models"][m] = metrics(td["temp.diff"].to_numpy(), pred)
        cross.append(row)
    # Paired internal/external measurements, 3 distinct eggs in each time/colour cell.
    assert len(core) == 24 and core["egg.id"].nunique() == 24
    times = sorted(core.time.unique())
    assert times == [6, 12, 18, 24]
    coregroups = []
    corepoints = []
    for t in times:
        brown = core[(core.time == t) & (core.color == "brown")]
        white = core[(core.time == t) & (core.color == "white")]
        assert len(brown) == len(white) == 3
        bi = brown[["interior", "exterior"]].to_numpy()
        wi = white[["interior", "exterior"]].to_numpy()
        contrast = bi.mean(axis=0) - wi.mean(axis=0)
        coregroups.append((bi, wi))
        corepoints.append(
            {
                "time_minutes": int(t),
                "n_per_colour": 3,
                "interior_brown_minus_white": float(contrast[0]),
                "surface_brown_minus_white": float(contrast[1]),
                "surface_minus_interior_colour_contrast": float(
                    contrast[1] - contrast[0]
                ),
            }
        )
    coremean = np.mean(
        [
            [v["interior_brown_minus_white"], v["surface_brown_minus_white"]]
            for v in corepoints
        ],
        axis=0,
    )
    # Conditional stratified egg bootstrap. Whole paired observations stay together.
    rng = np.random.default_rng(SEED)
    tg = strata(classes)
    vg = strata(tclasses)
    boot = []
    for _ in range(a.bootstrap):
        ti = resample(rng, tg)
        vi = resample(rng, vg)
        yb = recenter_white(y[ti], classes[ti])
        vy = recenter_white(yt[vi], tclasses[vi])
        row = {}
        for label, target in [
            ("sun", train.sun_temp_diff.to_numpy()),
            ("darkroom", train.dark_temp_diff.to_numpy()),
            ("paired", y),
        ]:
            b = fit(x[ti], recenter_white(target[ti], classes[ti]))
            row["brightness_beta_" + label] = float(b[2])
        for m in MODELS:
            b = fit(xmodels[m][ti], yb)
            pred = tmodels[m][vi] @ b
            row["test_rmse_" + m] = float(np.sqrt(np.mean((vy - pred) ** 2)))
            if "brightness" in MODELS[m]:
                row["paired_brightness_beta_" + m] = float(
                    b[MODELS[m].index("brightness")]
                )
        row["test_rmse_gain_brightness_over_intercept"] = (
            row["test_rmse_intercept_only"] - row["test_rmse_brightness"]
        )
        row["test_rmse_gain_brightness_over_class_only"] = (
            row["test_rmse_colour_class_only"] - row["test_rmse_brightness"]
        )
        row["test_rmse_gain_brightness_over_mass"] = (
            row["test_rmse_mass_only"] - row["test_rmse_brightness"]
        )
        row["test_rmse_gain_brightness_over_class"] = (
            row["test_rmse_colour_class"] - row["test_rmse_colour_class_brightness"]
        )
        row["test_rmse_gain_continuous_brightness_over_class_model"] = (
            row["test_rmse_colour_class"] - row["test_rmse_brightness"]
        )
        cell = []
        for bi, wi in coregroups:
            bs = bi[rng.integers(0, 3, 3)].mean(axis=0)
            ws = wi[rng.integers(0, 3, 3)].mean(axis=0)
            cell.append(bs - ws)
        value = np.mean(cell, axis=0)
        row["interior_colour_contrast"] = float(value[0])
        row["surface_colour_contrast"] = float(value[1])
        row["surface_minus_interior_colour_contrast"] = float(value[1] - value[0])
        boot.append(row)
    bs = pd.DataFrame(boot)
    cis = {col: interval(bs[col].to_numpy()) for col in bs.columns}
    result = {
        "problem_id": "BIO-10092",
        "analysis_kind": "paired_dark_control_plus_strict_heldout_initial_temperature_transport",
        "seed": SEED,
        "bootstrap_replicates": a.bootstrap,
        "source": {
            "dataset_doi": "10.6084/m9.figshare.9745109.v1",
            "paper_doi": "10.1038/s41559-019-1003-2",
            "license": "CC BY 4.0",
            "Dataset4_sha256": sha(a.input_dir / "Dataset4.xlsx"),
            "Dataset6_sha256": sha(a.input_dir / "Dataset6.csv"),
        },
        "design": {
            "original_rows": len(d),
            "unique_egg_ids": int(d.id.nunique()),
            "paired_training_chickens": len(train),
            "heldout_chickens": len(test),
            "train_test_egg_id_overlap": 0,
            "cohort_counts": [
                {"trial": t, "species": sp, "n": int(n)}
                for (t, sp), n in d.groupby(["trial", "species"]).size().items()
            ],
            "outcome": "Published white-reference temperature-difference summary over a 25-minute assay, degrees C; not degrees C/minute",
            "training_endpoint": "Sun/incubation temp.diff minus darkroom temp.diff for the same egg",
            "predictors": "Original author-standardized colour, brightness and mass values; no held-out outcomes used to fit or recalibrate models",
            "training_mass_range": [float(train.mass.min()), float(train.mass.max())],
        },
        "models": fits,
        "training_brightness_partial_effects": direction,
        "heldout_chicken_by_colour": groupmetrics,
        "heldout_RMSE_gain_brightness_over_mass": fits["mass_only"][
            "heldout_chicken_metrics"
        ]["rmse"]
        - fits["brightness"]["heldout_chicken_metrics"]["rmse"],
        "heldout_RMSE_gain_brightness_over_colour_class": fits["colour_class"][
            "heldout_chicken_metrics"
        ]["rmse"]
        - fits["colour_class_brightness"]["heldout_chicken_metrics"]["rmse"],
        "non_chicken_extrapolation": cross,
        "interior_surface_check": {
            "distinct_eggs": 24,
            "time_stratified_contrasts": corepoints,
            "equal_time_mean_interior_contrast": float(coremean[0]),
            "equal_time_mean_surface_contrast": float(coremean[1]),
            "equal_time_mean_surface_minus_interior_contrast": float(
                coremean[1] - coremean[0]
            ),
        },
        "conditional_stratified_egg_bootstrap_95pct_intervals": cis,
        "limits": [
            "Intervals condition on archived per-egg summaries and original exposure environments; no minute-by-egg/trial-date source trajectories are supplied",
            "White-reference centering is recomputed inside bootstrap; per-egg sun/dark pairs and core/surface pairs remain together",
            "Brightness and pigment class are not randomized across breeds; the sun-associated contrast does not isolate pigment from every structural/genetic correlate",
            "The dark-room comparison also changes environmental conditions; absent raw radiation/airflow/temperature trajectories, it cannot isolate radiative absorptance",
            "No embryo survival, heat flux, infrared absorptance or wild-bird fitness is measured",
            "Initial-temperature cohorts and non-chicken species come from one archive/location; no global climate or independent-study replication is claimed",
            "Predation, background matching and historical origin are outside these measured thermal outcomes",
        ],
        "versions": {
            "python": sys.version,
            "numpy": importlib.metadata.version("numpy"),
            "pandas": importlib.metadata.version("pandas"),
        },
        "script_sha256": sha(__file__),
    }
    save(a.out / "results.json", result)
    train.to_csv(a.out / "paired_training_eggs.csv", index=False)
    predictions.to_csv(a.out / "heldout_chicken_predictions.csv", index=False)
    bs.to_csv(
        a.out / "conditional_bootstrap.csv.gz",
        index=False,
        compression={"method": "gzip", "mtime": 0},
    )
    print(
        json.dumps(
            {
                "paired_brightness_effects": direction,
                "heldout_model_metrics": {
                    m: z["heldout_chicken_metrics"] for m, z in fits.items()
                },
                "RMSE_gain_brightness": result[
                    "heldout_RMSE_gain_brightness_over_mass"
                ],
                "interior_surface_check": result["interior_surface_check"],
                "key_intervals": {
                    k: v
                    for k, v in cis.items()
                    if k
                    in [
                        "brightness_beta_sun",
                        "brightness_beta_darkroom",
                        "brightness_beta_paired",
                        "test_rmse_gain_brightness_over_mass",
                        "paired_brightness_beta_colour_class_brightness",
                        "test_rmse_gain_brightness_over_class",
                        "interior_colour_contrast",
                        "surface_colour_contrast",
                        "surface_minus_interior_colour_contrast",
                    ]
                },
                "non_chicken": cross,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()

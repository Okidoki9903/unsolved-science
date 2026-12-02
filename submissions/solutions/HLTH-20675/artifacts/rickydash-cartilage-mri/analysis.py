"""Fixed simple mechanical references; all actual evaluation holds out animals."""

import argparse, csv, gzip, hashlib, json, math
from pathlib import Path
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

MODELS = ("mean", "region", "region_group", "region_group_t2", "region_group_cw100")


def dump(path, x):
    path.write_text(json.dumps(x, indent=2, allow_nan=False) + "\n")


def compressed(path, x):
    # mtime=0 makes the resampling design portable and deterministic.
    with gzip.GzipFile(filename=str(path), mode="wb", mtime=0) as f:
        f.write(json.dumps(x, separators=(",", ":"), allow_nan=False).encode())


def profile_mean(profile):
    valid = [x for x in profile if x is not None and math.isfinite(x) and x > 0]
    return (float(np.mean(valid)) if len(valid) >= 10 else None, len(valid))


def load_rows(root):
    rows = list(csv.DictReader((root / "data/source_subset.csv").open()))
    for r in rows:
        r["roi"] = int(r["roi"])
        r["sample_index"] = int(r["sample_index"])
        for name, key in [("t2", "T2_profile_ms"), ("cw100", "CW100_profile_ms")]:
            r[name], r[name + "_valid_depth_points"] = profile_mean(json.loads(r[key]))
        for name, key in [("Eeq", "source_Eeq_Pa"), ("Edyn", "source_Edyn_Pa")]:
            r[name] = float(r[key]) / 1e6 if r[key] else None
        r["feature_source_roi"] = r["roi"]
    return rows


def eligible(rows, target):
    return [
        r
        for r in rows
        if all(
            r.get(k) is not None and math.isfinite(r[k]) and r[k] > 0
            for k in ("t2", "cw100", target)
        )
    ]


def design(rows, model, regions):
    if model == "mean":
        return np.ones((len(rows), 1))
    x = [[float(r["roi"] == i) for i in regions] for r in rows]
    if "group" in model:
        for r, z in zip(rows, x):
            z.append(float(r["group"] == "experimental"))
    feature = (
        "t2" if model.endswith("_t2") else "cw100" if model.endswith("_cw100") else None
    )
    if feature:
        for r, z in zip(rows, x):
            z.append(r[feature])
    return np.array(x)


def predict(train, test, target, model, regions):
    x = design(train, model, regions)
    xt = design(test, model, regions)
    y = np.array([r[target] for r in train])
    beta, res, rank, s = np.linalg.lstsq(x, y, rcond=None)
    assert rank == x.shape[1], (model, rank, x.shape)
    return xt @ beta, {
        "coefficients": beta.tolist(),
        "rank": int(rank),
        "columns": x.shape[1],
        "singular_values": s.tolist(),
    }


def leave_pony_out(rows, target, model):
    pred = np.empty(len(rows))
    folds = []
    regions = sorted({r["roi"] for r in rows})
    for animal in sorted({r["animal_id"] for r in rows}):
        train = [r for r in rows if r["animal_id"] != animal]
        idx = [i for i, r in enumerate(rows) if r["animal_id"] == animal]
        pp, fit = predict(train, [rows[i] for i in idx], target, model, regions)
        pred[idx] = pp
        folds.append(
            {
                "test_animal": animal,
                "training_animals": sorted({r["animal_id"] for r in train}),
                **fit,
            }
        )
    return pred, folds


def score(rows, pred, target):
    err = np.array(pred) - np.array([r[target] for r in rows])
    animals = sorted({r["animal_id"] for r in rows})
    mse = {
        a: float(
            np.mean([err[i] ** 2 for i, r in enumerate(rows) if r["animal_id"] == a])
        )
        for a in animals
    }
    mae = {
        a: float(
            np.mean([abs(err[i]) for i, r in enumerate(rows) if r["animal_id"] == a])
        )
        for a in animals
    }
    return {
        "animal_balanced_RMSE_MPa": float(np.sqrt(np.mean(list(mse.values())))),
        "mean_animal_RMSE_MPa": float(np.mean(np.sqrt(list(mse.values())))),
        "animal_balanced_MAE_MPa": float(np.mean(list(mae.values()))),
        "animal_MSE_MPa2": mse,
        "group_RMSE_MPa": {
            g: float(
                np.sqrt(
                    np.mean(
                        [
                            v
                            for a, v in mse.items()
                            if next(r for r in rows if r["animal_id"] == a)["group"]
                            == g
                        ]
                    )
                )
            )
            for g in ("experimental", "control")
        },
        "region_RMSE_MPa": {
            str(k): float(
                np.sqrt(
                    np.mean([err[i] ** 2 for i, r in enumerate(rows) if r["roi"] == k])
                )
            )
            for k in sorted({r["roi"] for r in rows})
        },
        "negative_predictions": int(np.sum(np.array(pred) < 0)),
    }


def record_predictions(out, rows, pred, split, target, model, variant="paired"):
    for r, p in zip(rows, pred):
        out.append(
            {
                "split": split,
                "target": target,
                "model": model,
                "alignment": variant,
                "sample_index": r["sample_index"],
                "animal_id": r["animal_id"],
                "side": r["side"],
                "group": r["group"],
                "roi": r["roi"],
                "feature_source_roi": r["feature_source_roi"],
                "measured_MPa": r[target],
                "predicted_MPa": float(p),
                "error_MPa": float(p - r[target]),
            }
        )


def run(root):
    assert (
        hashlib.sha256((root / "protocol.json").read_bytes()).hexdigest()
        == json.loads((root / "results/protocol_freeze.json").read_text())[
            "protocol_sha256"
        ]
    )
    raw = load_rows(root)
    summary = {
        "problem_id": "HLTH-20675",
        "tissue": "Native cartilage adjacent to repaired defects; matched locations in untreated controls",
        "units": "qMRI ms; independent modulus MPa (source Pa /1e6)",
        "eligibility": {},
        "leave_pony_out": {},
        "comparisons": {},
        "group_transfer": {},
        "spatial_specificity": {},
    }
    predictions = []
    allfolds = {}
    animals = sorted({r["animal_id"] for r in raw})
    rng = np.random.Generator(np.random.PCG64(20261202))
    bootstrap = rng.integers(0, len(animals), (20000, len(animals)))
    compressed(
        root / "results/bootstrap_indices.json.gz",
        {"animals": animals, "indices": bootstrap.tolist()},
    )
    for target in ("Eeq", "Edyn"):
        rows = eligible(raw, target)
        actual_animals = sorted({r["animal_id"] for r in rows})
        assert actual_animals == animals
        summary["eligibility"][target] = {
            "animals": len(actual_animals),
            "samples": len({r["sample_index"] for r in rows}),
            "ROIs": len(rows),
            "excluded_records": [
                {"sample_index": r["sample_index"], "roi": r["roi"]}
                for r in raw
                if r not in rows
            ],
            "target_range_MPa": [
                min(r[target] for r in rows),
                max(r[target] for r in rows),
            ],
        }
        results = {}
        allfolds[target] = {}
        for model in MODELS:
            pp, ff = leave_pony_out(rows, target, model)
            results[model] = score(rows, pp, target)
            allfolds[target][model] = ff
            record_predictions(predictions, rows, pp, "leave_pony_out", target, model)
        summary["leave_pony_out"][target] = results
        summary["comparisons"][target] = {}
        for base in ("region_group", "region_group_t2"):
            delta = np.array(
                [
                    results[base]["animal_MSE_MPa2"][a]
                    - results["region_group_cw100"]["animal_MSE_MPa2"][a]
                    for a in animals
                ]
            )
            ci = np.quantile(np.mean(delta[bootstrap], axis=1), [0.025, 0.975])
            summary["comparisons"][target]["cw100_vs_" + base] = {
                "baseline_minus_cw100_MSE_MPa2": float(np.mean(delta)),
                "conditional_animal_bootstrap_95pct_MSE_difference_MPa2": ci.tolist(),
                "improved_animals": int(np.sum(delta > 0)),
                "worsened_animals": int(np.sum(delta < 0)),
                "animal_MSE_differences_MPa2": dict(zip(animals, delta.tolist())),
            }
        # Different animals and a changed biological group; never fit the target group.
        summary["group_transfer"][target] = {}
        for testgroup in ("experimental", "control"):
            train = [r for r in rows if r["group"] != testgroup]
            test = [r for r in rows if r["group"] == testgroup]
            tr = {
                "training_animals": sorted({r["animal_id"] for r in train}),
                "test_animals": sorted({r["animal_id"] for r in test}),
                "models": {},
            }
            for model in ("region", "region_t2", "region_cw100"):
                pp, fit = predict(train, test, target, model, [1, 2, 3, 4])
                # Score may contain only one group; preserve equal animal weight.
                err = pp - np.array([r[target] for r in test])
                mse = {
                    a: float(
                        np.mean(
                            [
                                err[i] ** 2
                                for i, r in enumerate(test)
                                if r["animal_id"] == a
                            ]
                        )
                    )
                    for a in tr["test_animals"]
                }
                tr["models"][model] = {
                    "animal_balanced_RMSE_MPa": float(
                        np.sqrt(np.mean(list(mse.values())))
                    ),
                    "animal_MSE_MPa2": mse,
                    "negative_predictions": int(np.sum(pp < 0)),
                    **fit,
                }
                record_predictions(
                    predictions, test, pp, "transfer_to_" + testgroup, target, model
                )
            summary["group_transfer"][target]["test_" + testgroup] = tr
        # Common interior locations for every deliberately mismatched MRI profile.
        lookup = {(r["sample_index"], r["roi"]): r for r in rows}
        interior = [
            r
            for r in rows
            if r["roi"] in (2, 3)
            and all((r["sample_index"], r["roi"] + k) in lookup for k in (-1, 1))
        ]
        summary["spatial_specificity"][target] = {}
        for shift in (-1, 0, 1):
            data = []
            for r in interior:
                z = dict(r)
                q = lookup[(r["sample_index"], r["roi"] + shift)]
                z["t2"] = q["t2"]
                z["cw100"] = q["cw100"]
                z["feature_source_roi"] = q["roi"]
                data.append(z)
            sr = {
                "ROIs": len(data),
                "animals": len({r["animal_id"] for r in data}),
                "models": {},
            }
            for model in ("region_group", "region_group_t2", "region_group_cw100"):
                pp, ff = leave_pony_out(data, target, model)
                sr["models"][model] = score(data, pp, target)
                record_predictions(
                    predictions,
                    data,
                    pp,
                    "interior_leave_pony_out",
                    target,
                    model,
                    f"ROI_shift_{shift:+d}",
                )
            summary["spatial_specificity"][target][str(shift)] = sr
    # Paired animal feature bundles; source and target groups remain unchanged.
    rows = eligible(raw, "Eeq")
    lookup = {(r["animal_id"], r["side"], r["roi"]): r for r in rows}
    assert len(rows) == 80 and len(lookup) == 80
    arng = np.random.Generator(np.random.PCG64(20261203))
    groups = {a: next(r["group"] for r in rows if r["animal_id"] == a) for a in animals}
    base_mse = (
        summary["leave_pony_out"]["Eeq"]["region_group"]["animal_balanced_RMSE_MPa"]
        ** 2
    )
    gains = []
    permutations = []
    for j in range(999):
        assignment = {}
        for g in ("experimental", "control"):
            aa = [a for a in animals if groups[a] == g]
            assignment.update(zip(aa, arng.permutation(aa).tolist()))
        changed = []
        for r in rows:
            z = dict(r)
            q = lookup[(assignment[r["animal_id"]], r["side"], r["roi"])]
            z["t2"] = q["t2"]
            z["cw100"] = q["cw100"]
            changed.append(z)
        pp, _ = leave_pony_out(changed, "Eeq", "region_group_cw100")
        gains.append(
            base_mse - score(changed, pp, "Eeq")["animal_balanced_RMSE_MPa"] ** 2
        )
        permutations.append([animals.index(assignment[a]) for a in animals])
    observed = summary["comparisons"]["Eeq"]["cw100_vs_region_group"][
        "baseline_minus_cw100_MSE_MPa2"
    ]
    tail = sum(g >= observed - 1e-14 for g in gains)
    summary["animal_bundle_null"] = {
        "permutations": 999,
        "seed": 20261203,
        "observed_MSE_gain_MPa2": observed,
        "at_least_observed": tail,
        "plus_one_Monte_Carlo_tail_fraction": (tail + 1) / 1000,
        "null_gain_range_MPa2": [min(gains), max(gains)],
        "interpretation": "Conditional animal-bundle exchangeability control within study groups; no clinical or causal inference",
    }
    compressed(
        root / "results/animal_bundle_null.json.gz",
        {"animals": animals, "assignments": permutations, "gains_MPa2": gains},
    )
    summary["profile_depth_validity"] = {
        k: {
            "minimum_valid_points": min(r[k + "_valid_depth_points"] for r in raw),
            "maximum_valid_points": max(r[k + "_valid_depth_points"] for r in raw),
        }
        for k in ("t2", "cw100")
    }
    dump(root / "results/summary.json", summary)
    dump(root / "results/folds.json", allfolds)
    with (root / "results/predictions.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(predictions[0]))
        w.writeheader()
        w.writerows(predictions)
    plots(root, summary, predictions)
    print(
        json.dumps(
            {
                "eligibility": summary["eligibility"],
                "primary_models": summary["leave_pony_out"]["Eeq"],
                "primary_comparisons": summary["comparisons"]["Eeq"],
                "null": summary["animal_bundle_null"],
            },
            indent=2,
        )
    )


def plots(root, result, predictions):
    plt.rcParams.update(
        {
            "font.size": 10,
            "axes.spines.right": False,
            "axes.spines.top": False,
            "savefig.dpi": 180,
        }
    )
    labels = ["Mean", "Region", "Region + group", "+ T2", "+ CW T1ρ 100Hz"]
    colors = ["#aaaaaa", "#777777", "#444444", "#3690c0", "#d95f02"]
    fig, ax = plt.subplots(1, 2, figsize=(11.2, 4.4), layout="constrained")
    for j, model in enumerate(MODELS):
        m = result["leave_pony_out"]["Eeq"][model]
        ax[0].scatter(
            [j] * 10,
            np.sqrt(list(m["animal_MSE_MPa2"].values())),
            s=25,
            color=colors[j],
        )
        ax[0].plot(
            [j - 0.23, j + 0.23], [m["animal_balanced_RMSE_MPa"]] * 2, c="black", lw=2
        )
    ax[0].set(
        xticks=range(5),
        xticklabels=labels,
        ylabel="Held-out pony equilibrium-modulus RMSE (MPa)",
        title="Both legs and every region held out together",
    )
    ax[0].tick_params(axis="x", labelrotation=35)
    pp = [
        r
        for r in predictions
        if r["split"] == "leave_pony_out"
        and r["target"] == "Eeq"
        and r["model"] == "region_group_cw100"
    ]
    for group, marker, color in [
        ("experimental", "o", "#d95f02"),
        ("control", "^", "#1b9e77"),
    ]:
        ss = [r for r in pp if r["group"] == group]
        ax[1].scatter(
            [r["measured_MPa"] for r in ss],
            [r["predicted_MPa"] for r in ss],
            label=group,
            color=color,
            marker=marker,
            s=26,
            alpha=0.8,
        )
    lo = min(0, min(r["predicted_MPa"] for r in pp))
    hi = max(max(r["predicted_MPa"], r["measured_MPa"]) for r in pp) * 1.03
    ax[1].plot([lo, hi], [lo, hi], "--", c="gray", lw=1)
    ax[1].set(
        xlim=(lo, hi),
        ylim=(lo, hi),
        xlabel="Measured equilibrium modulus (MPa)",
        ylabel="Predicted equilibrium modulus (MPa)",
        title="Native tissue beside repaired defects / controls",
    )
    ax[1].legend(frameon=False)
    fig.savefig(root / "figures/held_out_mechanics.png")
    fig.savefig(root / "figures/held_out_mechanics.pdf")
    plt.close(fig)
    fig, ax = plt.subplots(1, 2, figsize=(11.2, 4.2), layout="constrained")
    group_labels = ["Control → adjacent tissue", "Adjacent tissue → control"]
    for j, (model, label, color) in enumerate(
        [
            ("region", "Region", "#444444"),
            ("region_t2", "+ T2", "#3690c0"),
            ("region_cw100", "+ CW T1ρ", "#d95f02"),
        ]
    ):
        y = [
            result["group_transfer"]["Eeq"]["test_" + g]["models"][model][
                "animal_balanced_RMSE_MPa"
            ]
            for g in ("experimental", "control")
        ]
        ax[0].bar(
            np.arange(2) + (j - 1) * 0.23, y, width=0.23, label=label, color=color
        )
    ax[0].set(
        xticks=[0, 1],
        xticklabels=group_labels,
        ylabel="Equilibrium-modulus RMSE (MPa)",
        title="Transfer to entirely excluded biological group",
    )
    ax[0].set_ylim(
        0,
        max(
            result["group_transfer"]["Eeq"]["test_" + g]["models"][m][
                "animal_balanced_RMSE_MPa"
            ]
            for g in ("experimental", "control")
            for m in ("region", "region_t2", "region_cw100")
        )
        * 1.4,
    )
    ax[0].tick_params(axis="x", labelrotation=10)
    ax[0].legend(frameon=False)
    for model, label, color in [
        ("region_group", "Region + group", "#444444"),
        ("region_group_t2", "+ T2", "#3690c0"),
        ("region_group_cw100", "+ CW T1ρ", "#d95f02"),
    ]:
        ax[1].plot(
            [-1, 0, 1],
            [
                result["spatial_specificity"]["Eeq"][str(k)]["models"][model][
                    "animal_balanced_RMSE_MPa"
                ]
                for k in (-1, 0, 1)
            ],
            "o-",
            label=label,
            color=color,
        )
    ax[1].set(
        xticks=[-1, 0, 1],
        xticklabels=["Previous ROI", "Paired ROI", "Next ROI"],
        ylabel="Equilibrium-modulus RMSE (MPa)",
        title="Same 40 interior mechanical regions; pony held out",
    )
    ax[1].legend(frameon=False)
    fig.savefig(root / "figures/transfer_and_alignment.png")
    fig.savefig(root / "figures/transfer_and_alignment.pdf")
    plt.close(fig)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    run(p.parse_args().root)

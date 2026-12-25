#!/usr/bin/env python3
"""Reference/tissue/source transfer audit of original fossil eye-metal profiles."""

from pathlib import Path
from itertools import product, combinations
import argparse, hashlib, importlib.metadata, json, sys
import numpy as np
import pandas as pd

METALS = ["Fe", "Ti", "Cu", "Zn"]
MODERN = {
    "Dicentrachus labrax": 1,
    "Loligo vulgaris": 0,
    "Octopus vulgaris": 0,
    "Petromyzon marinus": 1,
}
RETINAL = {
    "Dicentrachus labrax": "choroid & RPE",
    "Loligo vulgaris": "RPL",
    "Octopus vulgaris": "RPL",
    "Petromyzon marinus": "choroid & RPE",
}
MODELS = ["nearest_centroid", "ridge_LDA", "nearest_taxon"]
ENCODINGS = ["log_absolute4", "log_Cu_Zn", "log_ratios2", "centred_log_ratios4"]
NAMES = {0: "cephalopod", 1: "vertebrate", -1: "tie"}


def sha(p):
    with Path(p).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def save(p, x):
    p.write_text(json.dumps(x, indent=2, allow_nan=False) + "\n")


def feature(raw, encoding):
    log = np.log10(raw)
    if encoding == "log_absolute4":
        return log
    if encoding == "log_Cu_Zn":
        return (log[:, 2] - log[:, 3])[:, None]
    if encoding == "log_ratios2":
        return np.column_stack([log[:, 2] - log[:, 3], log[:, 0] - log[:, 1]])
    if encoding == "centred_log_ratios4":
        return log - log.mean(axis=1, keepdims=True)
    raise ValueError(encoding)


def classify(x, y, q, model):
    mean = x.mean(axis=0)
    scale = x.std(axis=0)
    scale = np.where(scale > 1e-12, scale, 1.0)
    z = (x - mean) / scale
    t = (q - mean) / scale
    centre = [z[y == k].mean(axis=0) for k in [0, 1]]
    assert set(y) == {0, 1}
    if model == "nearest_centroid":
        distance = [np.sum((t - c) ** 2, axis=1) for c in centre]
        score = distance[0] - distance[1]
    elif model == "nearest_taxon":
        distance = [
            np.min(np.sum((t[:, None, :] - z[y == k][None, :, :]) ** 2, axis=2), axis=1)
            for k in [0, 1]
        ]
        score = distance[0] - distance[1]
    elif model == "ridge_LDA":
        residual = z - np.vstack([centre[int(k)] for k in y])
        cov = residual.T @ residual / max(len(x) - 2, 1)
        shrunk = 0.5 * cov + 0.5 * np.eye(x.shape[1])
        weight = np.linalg.solve(shrunk, centre[1] - centre[0])
        score = (t - 0.5 * (centre[1] + centre[0])) @ weight
    else:
        raise ValueError(model)
    prediction = np.where(score > 1e-10, 1, np.where(score < -1e-10, 0, -1))
    return prediction, score


def fossil_label(name):
    if name.startswith(("Knightia", "Tetradontiformes")):
        return 1, "core_known"
    if name.startswith("Keuppia"):
        return 0, "core_known"
    if name.startswith(("Mayomyzon", "Gilpichthys")):
        return 1, "expanded_source_assigned"
    return -1, "unknown"


def accuracy(rows):
    return sum(x["prediction_code"] == x["truth_code"] for x in rows) / len(rows)


def balanced(rows):
    return float(
        np.mean(
            [
                np.mean(
                    [x["prediction_code"] == k for x in rows if x["truth_code"] == k]
                )
                for k in [0, 1]
            ]
        )
    )


def colletter(index):
    out = ""
    while index:
        index, r = divmod(index - 1, 26)
        out = chr(65 + r) + out
    return out


def extract_geometry(path):
    table = pd.read_excel(path, sheet_name="Melanosome measurements", header=None)
    rows = []
    taxon = None
    for c in range(1, table.shape[1], 2):
        if isinstance(table.iloc[1, c], str):
            taxon = table.iloc[1, c].strip()
        tissue = table.iloc[2, c].strip()
        for i in range(3, len(table)):
            try:
                long = float(table.iloc[i, c])
                short = float(table.iloc[i, c + 1])
            except (TypeError, ValueError):
                continue
            if not np.isfinite(long) or not np.isfinite(short):
                continue
            assert long > 0 and short > 0
            rows.append(
                {
                    "taxon": taxon,
                    "tissue": tissue,
                    "long_um": long,
                    "short_um": short,
                    "source_row": i + 1,
                    "source_long_cell": colletter(c + 1) + str(i + 1),
                    "source_short_cell": colletter(c + 2) + str(i + 1),
                    "numeric_pair_in_axis_header_row": i == 3,
                }
            )
    return pd.DataFrame(rows)


def main():
    root = Path(__file__).resolve().parent
    ap = argparse.ArgumentParser()
    ap.add_argument("--input", type=Path, default=root / "input/rogers_original.xlsx")
    ap.add_argument("--out", type=Path, default=root / "results")
    a = ap.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    assert a.input.stat().st_size == 54858
    with a.input.open("rb") as f:
        assert (
            hashlib.file_digest(f, "md5").hexdigest()
            == "ff7726f575e0869cb8a21bd43080abd2"
        )
    d = pd.read_excel(a.input, sheet_name="xrf concentration data")
    d = d.rename(columns={"Taxon (specimen)": "taxon"})
    for c in ["taxon", "tissue"]:
        d[c] = d[c].str.strip()
    d["source_row"] = np.arange(len(d)) + 2
    raw = d[[m + " concentration" for m in METALS]].to_numpy(float)
    assert raw.shape == (48, 4) and np.all(raw > 0) and not d.isna().any().any()
    assert all(n == 3 for n in d.groupby(["taxon", "tissue"]).size())
    names = sorted(MODERN)
    labels = np.array([MODERN[n] for n in names])
    fossils = sorted(set(d.taxon) - set(names))
    assert len(fossils) == 8
    tissues = {n: sorted(d[d.taxon == n].tissue.unique()) for n in names}
    scenarios = [
        {
            "scenario": "all_tissues",
            "selection": {n: tissues[n] for n in names},
            "retinal_primary": False,
        }
    ]
    for i, choice in enumerate(product(*(tissues[n] for n in names)), 1):
        selection = dict(zip(names, choice))
        primary = selection == RETINAL
        scenarios.append(
            {
                "scenario": "retinal" if primary else f"choice_{i:03d}",
                "selection": {n: [selection[n]] for n in names},
                "retinal_primary": primary,
            }
        )
    assert len(scenarios) == 13 and sum(x["retinal_primary"] for x in scenarios) == 1
    modernrows = []
    fossilrows = []
    roirows = []
    droprows = []
    summaries = []
    prototype_rows = []
    for encoding in ENCODINGS:
        allfeatures = feature(raw, encoding)
        tissuepoints = {
            (n, t): allfeatures[(d.taxon == n) & (d.tissue == t)].mean(axis=0)
            for n, t in d.groupby(["taxon", "tissue"]).groups
        }
        fossilpoints = {n: allfeatures[d.taxon == n].mean(axis=0) for n in fossils}
        for scenario in scenarios:
            sid = scenario["scenario"]
            x = np.vstack(
                [
                    np.mean(
                        [tissuepoints[(n, t)] for t in scenario["selection"][n]], axis=0
                    )
                    for n in names
                ]
            )
            for n, p in zip(names, x):
                prototype_rows.append(
                    {
                        "encoding": encoding,
                        "scenario": sid,
                        "taxon": n,
                        "label": NAMES[MODERN[n]],
                        "features": [float(v) for v in p],
                    }
                )
            for model in MODELS:
                key = {"encoding": encoding, "scenario": sid, "model": model}
                modern = []
                for holdout, name in enumerate(names):
                    use = np.arange(len(names)) != holdout
                    pred, score = classify(x[use], labels[use], x[[holdout]], model)
                    row = {
                        **key,
                        "heldout_genus": name,
                        "truth_code": int(labels[holdout]),
                        "prediction_code": int(pred[0]),
                        "prediction": NAMES[int(pred[0])],
                        "score": float(score[0]),
                    }
                    modern.append(row)
                    modernrows.append(row)
                pred, score = classify(
                    x, labels, np.vstack([fossilpoints[n] for n in fossils]), model
                )
                core = []
                expanded = []
                target = []
                for n, p, s in zip(fossils, pred, score):
                    truth, status = fossil_label(n)
                    fpoint = fossilpoints[n]
                    outside = int(
                        np.sum((fpoint < x.min(axis=0)) | (fpoint > x.max(axis=0)))
                    )
                    row = {
                        **key,
                        "specimen": n,
                        "truth_code": truth,
                        "control_status": status,
                        "prediction_code": int(p),
                        "prediction": NAMES[int(p)],
                        "score": float(s),
                        "features_outside_modern_prototype_range": outside,
                    }
                    fossilrows.append(row)
                    if status == "core_known":
                        core.append(row)
                        expanded.append(row)
                    elif status == "expanded_source_assigned":
                        expanded.append(row)
                    else:
                        target.append(row)
                    q = allfeatures[d.taxon == n]
                    rp, rs = classify(x, labels, q, model)
                    for source, p0, s0 in zip(d[d.taxon == n].source_row, rp, rs):
                        roirows.append(
                            {
                                **key,
                                "specimen": n,
                                "source_row": int(source),
                                "prediction_code": int(p0),
                                "prediction": NAMES[int(p0)],
                                "score": float(s0),
                            }
                        )
                for holdout, name in enumerate(names):
                    use = np.arange(len(names)) != holdout
                    p, s = classify(
                        x[use],
                        labels[use],
                        np.vstack([fossilpoints[n] for n in fossils]),
                        model,
                    )
                    for n, p0, s0 in zip(fossils, p, s):
                        droprows.append(
                            {
                                **key,
                                "deleted_reference_genus": name,
                                "specimen": n,
                                "prediction_code": int(p0),
                                "prediction": NAMES[int(p0)],
                                "score": float(s0),
                            }
                        )
                observed = accuracy(modern)
                permuted = []
                for positive in combinations(range(4), 2):
                    yy = np.zeros(4, dtype=int)
                    yy[list(positive)] = 1
                    correct = 0
                    for holdout in range(4):
                        use = np.arange(4) != holdout
                        p, _ = classify(x[use], yy[use], x[[holdout]], model)
                        correct += int(p[0] == yy[holdout])
                    permuted.append(correct / 4)
                pvalue = sum(z >= observed - 1e-12 for z in permuted) / 6
                assert pvalue >= 1 / 3 - 1e-12
                summaries.append(
                    {
                        **key,
                        "modern_holdout_correct": int(observed * 4),
                        "modern_holdout_total": 4,
                        "modern_holdout_accuracy": observed,
                        "modern_holdout_balanced_accuracy": balanced(modern),
                        "core_fossils_correct": int(accuracy(core) * len(core)),
                        "core_fossils_total": len(core),
                        "core_fossils_balanced_accuracy": balanced(core),
                        "expanded_source_assigned_correct": int(
                            round(accuracy(expanded) * len(expanded))
                        ),
                        "expanded_source_assigned_total": len(expanded),
                        "expanded_source_assigned_balanced_accuracy": balanced(
                            expanded
                        ),
                        "passes_finite_core_control_gate": observed == 1
                        and accuracy(core) == 1,
                        "passes_expanded_control_gate": observed == 1
                        and accuracy(expanded) == 1,
                        "six_balanced_label_permutation_accuracies": permuted,
                        "exact_taxon_exchangeable_permutation_diagnostic_p": pvalue,
                        "unknown_proxy_assignments": {
                            z["specimen"]: z["prediction"] for z in target
                        },
                    }
                )
    m = pd.DataFrame(modernrows)
    f = pd.DataFrame(fossilrows)
    r = pd.DataFrame(roirows)
    drops = pd.DataFrame(droprows)
    g = extract_geometry(a.input)
    assert len(g) == 656 and int(g.numeric_pair_in_axis_header_row.sum()) == 1
    geometric_counts = [
        {"taxon": n, "tissue": t, "melanosomes": int(count)}
        for (n, t), count in g.groupby(["taxon", "tissue"]).size().items()
    ]
    primary = next(
        s
        for s in summaries
        if s["encoding"] == "log_Cu_Zn"
        and s["scenario"] == "retinal"
        and s["model"] == "nearest_centroid"
    )
    aggregation = []
    for enc in ENCODINGS:
        for model in MODELS:
            ss = [s for s in summaries if s["encoding"] == enc and s["model"] == model]
            one = [s for s in ss if s["scenario"] != "all_tissues"]
            aggregation.append(
                {
                    "encoding": enc,
                    "model": model,
                    "all_scenarios": len(ss),
                    "one_tissue_scenarios": len(one),
                    "modern_correct_range": [
                        min(s["modern_holdout_correct"] for s in ss),
                        max(s["modern_holdout_correct"] for s in ss),
                    ],
                    "core_fossil_correct_range": [
                        min(s["core_fossils_correct"] for s in ss),
                        max(s["core_fossils_correct"] for s in ss),
                    ],
                    "scenarios_passing_core_gate": sum(
                        s["passes_finite_core_control_gate"] for s in ss
                    ),
                    "scenarios_passing_expanded_gate": sum(
                        s["passes_expanded_control_gate"] for s in ss
                    ),
                    "unknown_assignment_counts_all": {
                        n: {
                            label: sum(
                                s["unknown_proxy_assignments"][n] == label for s in ss
                            )
                            for label in NAMES.values()
                        }
                        for n in primary["unknown_proxy_assignments"]
                    },
                    "unknown_assignment_counts_passing_core_gate": {
                        n: {
                            label: sum(
                                s["unknown_proxy_assignments"][n] == label
                                for s in ss
                                if s["passes_finite_core_control_gate"]
                            )
                            for label in NAMES.values()
                        }
                        for n in primary["unknown_proxy_assignments"]
                    },
                }
            )
    result = {
        "problem_id": "BIO-10067",
        "analysis_kind": "original_eye_metal_reference_tissue_and_fossil_transfer_audit",
        "source_doi": "10.5061/dryad.c5c7601",
        "source_sha256": sha(a.input),
        "source_license": "CC0-1.0",
        "models": MODELS,
        "encodings": ENCODINGS,
        "metal_order": METALS,
        "data_grain": {
            "XRF_rows": len(d),
            "modern_genera": names,
            "modern_reference_classes": {n: NAMES[k] for n, k in MODERN.items()},
            "ROI_per_tissue": 3,
            "taxon_tissue_groups": int(d.groupby(["taxon", "tissue"]).ngroups),
            "fossil_specimens": fossils,
            "modern_individual_ids_available": False,
            "geometry_individual_ids_available": False,
            "geometry_pairs": len(g),
            "geometry_taxa": sorted(g.taxon.unique()),
            "geometry_vertebrate_genera": 1,
            "geometry_counts": geometric_counts,
            "geometry_header_pair_retained": True,
        },
        "feature_definitions": {
            "log_absolute4": "log10 Fe, Ti, Cu, Zn; micrograms per square centimetre before log",
            "log_Cu_Zn": "log10(Cu/Zn)",
            "log_ratios2": "log10(Cu/Zn),log10(Fe/Ti)",
            "centred_log_ratios4": "Each of four log10 concentrations minus their row mean",
        },
        "tissue_scenarios": scenarios,
        "modern_prototypes": prototype_rows,
        "withheld_reference_policy": {
            "Pohlsepia": {
                "source_assignment": "cephalopod in the 2019 primary paper",
                "benchmark_status": "withheld preservation comparison",
                "reason": "The source reports that preserved melanosomes are absent; its different preservation is not used as a melanosome hard-truth reference",
                "not_reclassified_here": True,
            }
        },
        "original_paper_scope": "Rogers et al. already discuss diagenetic variation. Their original LDA grouped taxon/tissue samples jointly; it is not this modern-training, fossil-testing benchmark.",
        "baseline": {
            "constant_vertebrate_modern_accuracy": 0.5,
            "constant_vertebrate_core_fossil_accuracy": 2 / 3,
            "constant_vertebrate_expanded_fossil_accuracy": 0.8,
            "constant_class_balanced_accuracy": 0.5,
            "ROI_rows_are_not_independent_animals": True,
        },
        "primary_fixed_setting": primary,
        "primary_fossil_results": [
            z
            for z in fossilrows
            if z["encoding"] == "log_Cu_Zn"
            and z["scenario"] == "retinal"
            and z["model"] == "nearest_centroid"
        ],
        "setting_summaries": summaries,
        "sensitivity_aggregation": aggregation,
        "all_settings": len(summaries),
        "all_settings_passing_core_gate": sum(
            s["passes_finite_core_control_gate"] for s in summaries
        ),
        "all_settings_passing_expanded_gate": sum(
            s["passes_expanded_control_gate"] for s in summaries
        ),
        "permutation_limit": "Only four modern genera with balanced 2-versus-2 labels admit six assignments. Global label complementation preserves accuracy, so no one-sided exact diagnostic can be below 2/6 under this scheme. This is not a phylogenetic p-value.",
        "limits": [
            "Proxy assignments compare only sampled modern vertebrate and cephalopod metal profiles, not all animals or a phylogenetic model",
            "The same genera, tissues and source data recur across settings; settings are sensitivity checks rather than independent evidence",
            "Three ROI means are measurement/spatial summaries and are never counted as three fossil animals",
            "No original modern individual IDs are supplied; genus holdout is conservative, specimen-specific dependence cannot be reconstructed",
            "Known fossil labels and core/expanded subsets are fixed from primary sources; Pohlsepia is withheld as an unknown rather than a hard truth control",
            "Fossilization, matrix, tissue and sampling may change metal profiles independently of clade; source transfer is tested, causal preservation mechanisms are not estimated",
            "Only one vertebrate genus appears in the geometry sheet, preventing a positive-class genus holdout",
            "No taxonomic affinity, posterior probability, new experiment or whole-problem solution is claimed",
        ],
        "script_sha256": sha(__file__),
        "versions": {
            "python": sys.version,
            "numpy": importlib.metadata.version("numpy"),
            "pandas": importlib.metadata.version("pandas"),
        },
    }
    save(a.out / "results.json", result)
    d.to_csv(a.out / "xrf_curated.csv", index=False)
    g.to_csv(a.out / "geometry_curated.csv", index=False)
    m.to_csv(a.out / "modern_genus_holdouts.csv", index=False)
    f.to_csv(a.out / "fossil_specimen_predictions.csv", index=False)
    r.to_csv(
        a.out / "fossil_ROI_sensitivity.csv.gz",
        index=False,
        compression={"method": "gzip", "mtime": 0},
    )
    drops.to_csv(
        a.out / "reference_deletion_sensitivity.csv.gz",
        index=False,
        compression={"method": "gzip", "mtime": 0},
    )
    pd.DataFrame(
        [
            {k: v for k, v in s.items() if not isinstance(v, (dict, list))}
            for s in summaries
        ]
    ).to_csv(a.out / "setting_summaries.csv", index=False)
    print(
        json.dumps(
            {
                "primary": primary,
                "primary_fossils": result["primary_fossil_results"],
                "all_settings": len(summaries),
                "core_gate_passes": result["all_settings_passing_core_gate"],
                "expanded_gate_passes": result["all_settings_passing_expanded_gate"],
                "sensitivity": aggregation,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Raw CT metric replay and fixed-tree/order-held-out anatomy association test."""

from pathlib import Path
import argparse, gzip, hashlib, importlib.metadata, json, sys
import numpy as np
import pandas as pd
from Bio import Phylo
from scipy.linalg import cho_factor, cho_solve
from scipy.stats import t as tdist

SEED = 20261202
OUTCOMES = ["log_prominence", "log_expansion"]
MODELS = {
    "constant": ["intercept"],
    "mass_linear": ["intercept", "z_log_mass"],
    "mass_quadratic": ["intercept", "z_log_mass", "z_log_mass_squared"],
    "mass_quadratic_perch": [
        "intercept",
        "z_log_mass",
        "z_log_mass_squared",
        "Perching",
    ],
    "mass_quadratic_terrestrial": [
        "intercept",
        "z_log_mass",
        "z_log_mass_squared",
        "Terrestrial",
    ],
    "mass_quadratic_both": [
        "intercept",
        "z_log_mass",
        "z_log_mass_squared",
        "Perching",
        "Terrestrial",
    ],
}
LAMBDAS = [0.0, 0.5, 1.0]
FLUID = {"Taeniopygia_guttata", "Zonotrichia_leucophrys"}


def sha(p):
    with Path(p).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def save(p, x):
    p.write_text(json.dumps(x, indent=2, allow_nan=False) + "\n")


def raw_metrics(values):
    index = int(np.argmax(values))
    assert index >= 5 and index + 5 < len(values)
    central = values[index - 5 : index + 6]
    running = (
        np.convolve(central, np.ones(3), mode="same") / np.r_[2.0, np.full(9, 3.0), 2.0]
    )
    ratio = central / running
    return (
        float(ratio.std(ddof=1)),
        float(running.max() / np.mean([values[0], values[-1]])),
        index + 1,
    )


def prepare(inputdir):
    source = pd.read_csv(inputdir / "authored_metrics.csv")
    source = source.map(lambda x: x.strip() if isinstance(x, str) else x)
    areas = pd.read_csv(inputdir / "raw_areas.csv")
    rows = []
    for _, row in source.iterrows():
        x = areas[row.Row].dropna().to_numpy(float)
        assert np.all(x > 0)
        p, e, peak = raw_metrics(x)
        rows.append(
            {
                "specimen": row.Row,
                "Epithet": row.Epithet,
                "n_areas": len(x),
                "peak_index_1based": peak,
                "prominence": p,
                "expansion": e,
                "authored_prominence": float(row.LSTC),
                "authored_expansion": float(row.ExRat),
                "prominence_difference": p - row.LSTC,
                "expansion_difference": e - row.ExRat,
                **{
                    label: int(row[label] == "yes")
                    for label in ["Perching", "Terrestrial", "Fly", "Float", "Dive"]
                },
            }
        )
    specimens = pd.DataFrame(rows)
    assert len(specimens) == 67 and specimens.Epithet.nunique() == 44
    assert source.Row.nunique() == 67 and set(source.Row) == set(areas.columns[1:])
    for label in ["Perching", "Terrestrial", "Fly", "Float", "Dive"]:
        assert specimens.groupby("Epithet")[label].nunique().max() == 1
    means = (
        specimens.groupby("Epithet", sort=True)
        .agg(
            n_specimens=("specimen", "size"),
            prominence=("prominence", "mean"),
            expansion=("expansion", "mean"),
            authored_prominence=("authored_prominence", "mean"),
            authored_expansion=("authored_expansion", "mean"),
            Perching=("Perching", "first"),
            Terrestrial=("Terrestrial", "first"),
            Fly=("Fly", "first"),
            Float=("Float", "first"),
            Dive=("Dive", "first"),
        )
        .reset_index()
    )
    mass = pd.read_csv(inputdir / "avonet_focal.csv")
    assert len(mass) == 44 and mass.Epithet.nunique() == 44
    species = (
        means.merge(mass, on="Epithet", validate="one_to_one")
        .sort_values("Epithet")
        .reset_index(drop=True)
    )
    assert len(species) == 44
    species["log_mass"] = np.log(species.Mass)
    species["log_prominence"] = np.log(species.prominence)
    species["log_expansion"] = np.log(species.expansion)
    return specimens, species


def brownian(path, names):
    tree = Phylo.read(path, "nexus")
    tips = {x.name: x for x in tree.get_terminals()}
    assert set(names) == set(tips)
    depths = {tree.root: 0.0}
    for node in tree.find_clades(order="preorder"):
        for child in node.clades:
            depths[child] = depths[node] + float(child.branch_length or 0.0)
    heights = np.array([depths[tips[n]] for n in names])
    height = float(heights.mean())
    assert float(np.ptp(heights)) / height < 1e-6
    c = np.array(
        [
            [depths[tree.common_ancestor(tips[a], tips[b])] / height for b in names]
            for a in names
        ]
    )
    np.fill_diagonal(c, 1.0)
    assert np.linalg.eigvalsh(c).min() > 0
    return c, {
        "tips": len(tips),
        "mean_tip_height": height,
        "tip_height_range": [float(heights.min()), float(heights.max())],
        "relative_ultrametric_roundoff": float(np.ptp(heights) / height),
        "diagonal_set_to_one_for_clock_roundoff": True,
        "minimum_covariance_eigenvalue": float(np.linalg.eigvalsh(c).min()),
    }


def matrix(frame, features, mean, sd):
    z = (frame.log_mass.to_numpy() - mean) / sd
    cols = []
    for f in features:
        if f == "intercept":
            cols.append(np.ones(len(frame)))
        elif f == "z_log_mass":
            cols.append(z)
        elif f == "z_log_mass_squared":
            cols.append(z * z)
        else:
            cols.append(frame[f].to_numpy(float))
    return np.column_stack(cols)


def fit(x, y, c):
    factor = cho_factor(c, lower=True)
    ci_x = cho_solve(factor, x)
    ci_y = cho_solve(factor, y)
    information = x.T @ ci_x
    assert np.linalg.matrix_rank(information) == x.shape[1]
    variance = np.linalg.inv(information)
    beta = np.linalg.solve(information, x.T @ ci_y)
    res = y - x @ beta
    alpha = cho_solve(factor, res)
    s2 = np.sum(res * alpha, axis=0) / (len(x) - x.shape[1])
    se = np.sqrt(np.diag(variance)[:, None] * s2[None, :])
    crit = tdist.ppf(0.975, len(x) - x.shape[1])
    return beta, alpha, se, crit


def evaluate(species, cbase, dataset, lambdas):
    n = len(species)
    y = species[OUTCOMES].to_numpy()
    orders = sorted(species.Order1.unique())
    globalfits = []
    predrows = []
    for lam in lambdas:
        c = (1 - lam) * np.eye(n) + lam * cbase
        massmean = float(species.log_mass.mean())
        masssd = float(species.log_mass.std(ddof=0))
        for name, features in MODELS.items():
            x = matrix(species, features, massmean, masssd)
            beta, alpha, se, crit = fit(x, y, c)
            globalfits.append(
                {
                    "dataset": dataset,
                    "lambda": lam,
                    "model": name,
                    "n_species": n,
                    "features": features,
                    "mass_log_mean": massmean,
                    "mass_log_SD": masssd,
                    "coefficients": {
                        out: {f: float(beta[i, j]) for i, f in enumerate(features)}
                        for j, out in enumerate(OUTCOMES)
                    },
                    "conditional_GLS_95pct_intervals": {
                        out: {
                            f: [
                                float(beta[i, j] - crit * se[i, j]),
                                float(beta[i, j] + crit * se[i, j]),
                            ]
                            for i, f in enumerate(features)
                        }
                        for j, out in enumerate(OUTCOMES)
                    },
                }
            )
        for order in orders:
            test = np.flatnonzero(species.Order1.to_numpy() == order)
            train = np.flatnonzero(species.Order1.to_numpy() != order)
            tr = species.iloc[train]
            te = species.iloc[test]
            mu = float(tr.log_mass.mean())
            sd = float(tr.log_mass.std(ddof=0))
            ysd = y[train].std(axis=0, ddof=1)
            assert np.all(ysd > 0)
            ct = c[np.ix_(train, train)]
            cross = c[np.ix_(test, train)]
            for name, features in MODELS.items():
                x = matrix(tr, features, mu, sd)
                xx = matrix(te, features, mu, sd)
                beta, alpha, _, _ = fit(x, y[train], ct)
                prediction = xx @ beta + cross @ alpha
                for pos, index in enumerate(test):
                    row = {
                        "dataset": dataset,
                        "lambda": lam,
                        "model": name,
                        "Epithet": species.iloc[index].Epithet,
                        "heldout_order": order,
                        "n_training_species": len(train),
                        "Perching": int(species.iloc[index].Perching),
                        "Terrestrial": int(species.iloc[index].Terrestrial),
                    }
                    scaled = []
                    for j, out in enumerate(OUTCOMES):
                        residual = float(prediction[pos, j] - y[index, j])
                        scaled.append((residual / ysd[j]) ** 2)
                        row["observed_" + out] = float(y[index, j])
                        row["predicted_" + out] = float(prediction[pos, j])
                        row["training_SD_" + out] = float(ysd[j])
                        row["squared_standardized_error_" + out] = float(scaled[-1])
                    row["joint_standardized_squared_error"] = float(np.mean(scaled))
                    predrows.append(row)
    p = pd.DataFrame(predrows)
    summaries = []
    for (lam, name), b in p.groupby(["lambda", "model"], sort=True):
        row = {
            "dataset": dataset,
            "lambda": float(lam),
            "model": name,
            "n_species": len(b),
            "heldout_orders": len(orders),
            "joint_standardized_RMSE": float(
                np.sqrt(b.joint_standardized_squared_error.mean())
            ),
        }
        for out in OUTCOMES:
            err = b["predicted_" + out] - b["observed_" + out]
            row["RMSE_" + out] = float(np.sqrt(np.mean(err**2)))
            row["MAE_" + out] = float(np.mean(abs(err)))
        summaries.append(row)
    return globalfits, p, summaries


def main():
    root = Path(__file__).resolve().parent
    ap = argparse.ArgumentParser()
    ap.add_argument("--input-dir", type=Path, default=root / "input")
    ap.add_argument("--out", type=Path, default=root / "results")
    ap.add_argument("--bootstrap", type=int, default=5000)
    a = ap.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    specimens, species = prepare(a.input_dir)
    c, treeinfo = brownian(a.input_dir / "phylogeny.nex", species.Epithet.tolist())
    fits, predictions, summaries = evaluate(species, c, "all_species", LAMBDAS)
    keep = ~species.Epithet.isin(FLUID)
    fluid = species[keep].reset_index(drop=True)
    ff, fp, fs = evaluate(
        fluid, c[np.ix_(keep, keep)], "exclude_fluid_preserved", [1.0]
    )
    fits += ff
    predictions = pd.concat([predictions, fp], ignore_index=True)
    summaries += fs
    inferred = species["Mass.Source"].eq("Inferred")
    if inferred.any():
        keep = ~inferred
        sub = species[keep].reset_index(drop=True)
        f0, p0, s0 = evaluate(
            sub, c[np.ix_(keep, keep)], "exclude_inferred_mass", [1.0]
        )
        fits += f0
        predictions = pd.concat([predictions, p0], ignore_index=True)
        summaries += s0
    maxdiff = float(
        specimens[["prominence_difference", "expansion_difference"]]
        .abs()
        .to_numpy()
        .max()
    )
    if maxdiff > 1e-6:
        authored = species.copy()
        authored["log_prominence"] = np.log(authored.authored_prominence)
        authored["log_expansion"] = np.log(authored.authored_expansion)
        f0, p0, s0 = evaluate(authored, c, "authored_metric_sensitivity", [1.0])
        fits += f0
        predictions = pd.concat([predictions, p0], ignore_index=True)
        summaries += s0
    # Conditional test-cluster bootstrap of frozen order-held-out predictions.
    basepred = predictions[predictions.dataset == "all_species"]
    orders = sorted(species.Order1.unique())
    indexgroups = [np.flatnonzero(species.Order1.to_numpy() == o) for o in orders]
    errors = {}
    for lam in LAMBDAS:
        for name in MODELS:
            b = (
                basepred[(basepred["lambda"] == lam) & (basepred.model == name)]
                .set_index("Epithet")
                .loc[species.Epithet]
            )
            errors[(lam, name, "joint")] = b.joint_standardized_squared_error.to_numpy()
            for out in OUTCOMES:
                errors[(lam, name, out)] = (
                    b["predicted_" + out] - b["observed_" + out]
                ).to_numpy() ** 2
    rng = np.random.default_rng(SEED)
    bootstrap = []
    bootstrap_draws = []
    for _ in range(a.bootstrap):
        groups = rng.integers(0, len(orders), len(orders))
        bootstrap_draws.append(groups.tolist())
        indices = np.concatenate([indexgroups[i] for i in groups])
        row = {}
        for lam in LAMBDAS:
            for model in [
                "mass_quadratic_perch",
                "mass_quadratic_terrestrial",
                "mass_quadratic_both",
            ]:
                for out in ["joint", *OUTCOMES]:
                    baseline = np.sqrt(
                        errors[(lam, "mass_quadratic", out)][indices].mean()
                    )
                    new = np.sqrt(errors[(lam, model, out)][indices].mean())
                    row[f"lambda{lam:g}_{model}_{out}_RMSE_gain"] = float(
                        baseline - new
                    )
        bootstrap.append(row)
    b = pd.DataFrame(bootstrap)
    intervals = {name: np.quantile(b[name], [0.025, 0.975]).tolist() for name in b}
    perching_orders = [
        {
            "order": o,
            "n_species": len(g),
            "perching_yes": int(g.Perching.sum()),
            "perching_no": int((1 - g.Perching).sum()),
        }
        for o, g in species.groupby("Order1")
    ]
    within = []
    for name, g in specimens.groupby("Epithet"):
        if len(g) > 1:
            within.append(
                {
                    "Epithet": name,
                    "n_specimens": len(g),
                    "prominence_mean": float(g.prominence.mean()),
                    "prominence_SD": float(g.prominence.std(ddof=1)),
                    "expansion_mean": float(g.expansion.mean()),
                    "expansion_SD": float(g.expansion.std(ddof=1)),
                }
            )
    result = {
        "problem_id": "BIO-10089",
        "analysis_kind": "raw_CT_metric_replay_and_phylogenetic_order_heldout_anatomy_lifestyle_benchmark",
        "seed": SEED,
        "bootstrap_replicates": a.bootstrap,
        "source_hashes": {
            f: sha(a.input_dir / f)
            for f in [
                "raw_areas.csv",
                "authored_metrics.csv",
                "phylogeny.nex",
                "avonet_focal.csv",
            ]
        },
        "script_sha256": sha(__file__),
        "data_grain": {
            "specimens": len(specimens),
            "species": len(species),
            "orders": int(species.Order1.nunique()),
            "perching_species": int(species.Perching.sum()),
            "nonperching_species": int((1 - species.Perching).sum()),
            "fluid_preserved_species": sorted(FLUID),
            "inferred_body_masses": int(inferred.sum()),
            "mass_sources": species["Mass.Source"].value_counts().to_dict(),
            "orders_containing_both_perching_labels": [
                x for x in perching_orders if x["perching_yes"] and x["perching_no"]
            ],
            "all_order_label_counts": perching_orders,
        },
        "metric_reconstruction": {
            "maximum_absolute_difference_from_authored_CSV": maxdiff,
            "substantive_discrepancy_threshold": 1e-6,
            "substantive_discrepancies": int(
                (
                    (specimens.prominence_difference.abs() > 1e-6)
                    | (specimens.expansion_difference.abs() > 1e-6)
                ).sum()
            ),
            "expansion_denominator": "First and last areas of the entire profile; numerator is max3-point mean of central11; matches original MATLAB",
            "prominence": "Sample SD of central11area/moving-mean ratios, endpoint windows2ratherthan3",
        },
        "phylogeny": treeinfo,
        "model_features": MODELS,
        "fixed_lambdas": LAMBDAS,
        "primary_covariance_lambda": 1.0,
        "primary_baseline": "mass_quadratic",
        "primary_model": "mass_quadratic_perch",
        "outcome_definitions": {
            "log_prominence": "ln arithmetic species mean LSTC prominence",
            "log_expansion": "ln arithmetic species mean expansion ratio",
        },
        "heldout_prediction_method": "Leave complete BirdLife orders out; GLS fixed-tree conditional prediction includes training residual covariance; all phenotype scaling uses training species only",
        "global_fits": fits,
        "heldout_metrics": summaries,
        "conditional_frozen_prediction_order_bootstrap_95pct_intervals": intervals,
        "replicated_species_variation": within,
        "limits": [
            "Bone geometry is not a measurement of glycogen quantity, glycogen-cell activity, sensory signaling, or balance performance",
            "Locomotor categories are author-assigned lifestyle labels rather than behavioral performance measurements",
            "Mass is an AVONET species average from Dunning, not the CT specimen mass; areas have no cross-specimen physical scale used here",
            "Only one supplied point tree is used; Brownian GLS covariance and lambda values are fixed assumptions, not optimized or independently validated mechanisms",
            "Conditional GLS intervals omit tree/label uncertainty; order-bootstrap intervals reuse frozen cross-validation fits and omit training-model uncertainty",
            "Orders are coarse clade controls and are not fully independent; only one order contains both perching labels in this sample",
            "Repeated specimens are averaged within species and are not extra independent species",
            "The two fluid-preserved species exclusion is a partial preparation sensitivity; scanner/preparation variation cannot be fully reconstructed",
            "Existing PR3497/3133 already establish observational-score/causal-function ambiguity; this analysis does not claim that argument as new",
            "The2025ecomorphology raw dataset is not public according to its data availability statement and is not included as independent replication",
        ],
        "versions": {
            "python": sys.version,
            "numpy": importlib.metadata.version("numpy"),
            "pandas": importlib.metadata.version("pandas"),
            "biopython": importlib.metadata.version("biopython"),
            "scipy": importlib.metadata.version("scipy"),
        },
    }
    save(a.out / "results.json", result)
    specimens.to_csv(a.out / "specimen_metric_replay.csv", index=False)
    species.to_csv(a.out / "species_analysis.csv", index=False)
    predictions.to_csv(a.out / "heldout_predictions.csv", index=False)
    pd.DataFrame(summaries).to_csv(a.out / "heldout_metrics.csv", index=False)
    pd.DataFrame(c, index=species.Epithet, columns=species.Epithet).to_csv(
        a.out / "brownian_covariance.csv"
    )
    b.to_csv(
        a.out / "conditional_order_bootstrap.csv.gz",
        index=False,
        compression={"method": "gzip", "mtime": 0},
    )
    pd.DataFrame(
        bootstrap_draws, columns=[f"draw_{i}" for i in range(len(orders))]
    ).to_csv(
        a.out / "bootstrap_order_draws.csv.gz",
        index=False,
        compression={"method": "gzip", "mtime": 0},
    )
    primary = [
        v
        for v in fits
        if v["dataset"] == "all_species"
        and v["lambda"] == 1
        and v["model"] == "mass_quadratic_perch"
    ][0]
    print(
        json.dumps(
            {
                "data_grain": result["data_grain"],
                "metric_reconstruction": result["metric_reconstruction"],
                "primary_perching_coefficients": {
                    out: {
                        "coefficient": primary["coefficients"][out]["Perching"],
                        "CI": primary["conditional_GLS_95pct_intervals"][out][
                            "Perching"
                        ],
                    }
                    for out in OUTCOMES
                },
                "heldout": summaries,
                "primary_joint_RMSE_gain_CI": intervals[
                    "lambda1_mass_quadratic_perch_joint_RMSE_gain"
                ],
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()

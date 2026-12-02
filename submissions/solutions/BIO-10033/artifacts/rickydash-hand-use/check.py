"""Cross-check aggregate results against projected source columns and literal held-out residuals."""

import argparse
import json
from pathlib import Path
import re
from statistics import correlation
import xml.etree.ElementTree as ET

import numpy as np
import pandas as pd


def check(source, output):
    spec = (source / "InfantHandPreferencePredicts5yrLang.inp").read_text()
    names = re.search(r"names\s+are\s+(.*?);", spec, re.IGNORECASE | re.DOTALL)[
        1
    ].split()
    acquisitions = [f"Acq{age}mo" for age in range(6, 15)]
    bimanual = [f"Hi{age}" for age in range(18, 25)]
    projected = ["ID", "Cohort", *acquisitions]
    infant = pd.read_csv(
        source / "InfantHandPreferencePredicts5yrLang.dat",
        header=None,
        names=names,
        usecols=projected,
        na_values=[-999],
    ).set_index("ID")
    toddler = (
        pd.read_csv(
            source / "ToddlerHandPreferencePredicts5yrLang.csv",
            usecols=lambda k: k.strip() in ["ID", *bimanual],
            na_values=[-999, "*", "."],
        )
        .rename(columns=str.strip)
        .set_index("ID")
    )
    if (
        not infant.index.is_unique
        or not toddler.index.is_unique
        or set(infant.index) != set(toddler.index)
    ):
        raise ValueError("Unverified child pairing")
    df = infant.join(toddler, how="inner", validate="one_to_one").sort_index()
    expected = json.loads((output / "results.json").read_text())
    assert len(df) == expected["source_children"] == 90
    assert df[acquisitions].notna().sum().sum() == expected["infant_visits"]
    assert df[bimanual].notna().sum().sum() == expected["toddler_visits"]

    def average(columns, n):
        d = df[columns]
        return d.mean(axis=1).where(d.notna().sum(axis=1) >= n)

    def arrays(a, b, common=None):
        mask = a.notna() & b.notna()
        if common is not None:
            mask &= common
        return df.loc[mask, "Cohort"].to_numpy(), a[mask].to_numpy(), b[mask].to_numpy()

    ncheck = 0

    def equal(a, b):
        nonlocal ncheck
        np.testing.assert_allclose(a, b, atol=3e-12, rtol=0)
        ncheck += int(np.size(a))

    def point(w, x, y, result):
        equal(len(w), result["children"])
        fitted = np.zeros_like(x)
        base = np.zeros_like(x)
        for group in np.unique(w):
            train = w != group
            coef = np.linalg.lstsq(
                np.column_stack([np.ones(train.sum()), x[train]]), y[train], rcond=None
            )[0]
            fitted[~train] = coef[0] + coef[1] * x[~train]
            base[~train] = y[train].mean()
            expected_fold = next(row for row in result["folds"] if row["wave"] == group)
            equal(
                coef,
                [expected_fold["training_intercept"], expected_fold["training_slope"]],
            )
            for k, z in [
                ("linear", fitted),
                ("training_mean", base),
                ("carry_forward", x),
            ]:
                equal(
                    np.linalg.norm((y - z)[~train]) / np.sqrt((~train).sum()),
                    expected_fold["rmse"][k],
                )
        for k, z in [("linear", fitted), ("training_mean", base), ("carry_forward", x)]:
            equal(np.linalg.norm(y - z) / np.sqrt(len(x)), result["pooled"][k]["rmse"])
            equal(np.abs(y - z).mean(), result["pooled"][k]["mae"])
        equal(correlation(x, y), result["correlation"])
        for k, z in [
            ("linear", fitted),
            ("always_right", np.ones_like(x)),
            ("carry_forward", x),
        ]:
            pos = y > 0
            neg = y < 0
            recalls = [np.mean(z[pos] > 0), np.mean(z[neg] <= 0)]
            equal(
                recalls,
                [
                    result["direction"][k]["right_recall"],
                    result["direction"][k]["left_recall"],
                ],
            )
            equal(np.mean(recalls), result["direction"][k]["balanced_accuracy"])
            equal(
                ((z > 0) == pos)[pos | neg].mean(), result["direction"][k]["accuracy"]
            )

    def literal_draws(wave, x, y, shuffle=False):
        rng = np.random.default_rng(1003302 if shuffle else 1003301)
        draws = 10000
        factors = np.ones((draws, len(wave)))
        inputs = np.tile(x, (draws, 1))
        for g in sorted(set(wave)):
            sel = wave == g
            n = int(sel.sum())
            if shuffle:
                keys = rng.random((draws, n))
                inputs[:, sel] = x[sel][keys.argsort(axis=1)]
            else:
                factors[:, sel] = rng.multinomial(n, np.repeat(1 / n, n), size=draws)
        baseline_error = np.zeros(draws)
        fitted_error = np.zeros(draws)
        for g in sorted(set(wave)):
            test = wave == g
            wt = factors[:, ~test]
            train = inputs[:, ~test]
            center = (wt * train).sum(axis=1, keepdims=True) / wt.sum(
                axis=1, keepdims=True
            )
            mu = (wt * y[~test]).sum(axis=1, keepdims=True) / wt.sum(
                axis=1, keepdims=True
            )
            dx = train - center
            beta = (wt * dx * (y[~test] - mu)).sum(axis=1, keepdims=True) / (
                wt * dx * dx
            ).sum(axis=1, keepdims=True)
            residual = y[test] - mu
            baseline_error += np.sum(factors[:, test] * residual**2, axis=1)
            heldout_residual = residual - (inputs[:, test] - center) * beta
            fitted_error += np.sum(factors[:, test] * heldout_residual**2, axis=1)
        return np.sqrt(baseline_error / len(wave)), np.sqrt(fitted_error / len(wave))

    a, b = average(acquisitions, 6), average(bimanual, 4)
    primary = expected["primary"]
    w, x, y = arrays(a, b)
    point(w, x, y, primary)
    base, fit = literal_draws(w, x, y)
    for tag, z in [("gain", base - fit), ("baseline_rmse", base), ("linear_rmse", fit)]:
        equal(np.percentile(z, [2.5, 97.5]), primary["bootstrap95"][tag])
    base, fit = literal_draws(w, x, y, True)
    equal(
        np.sum(base - fit >= primary["gain"] - 1e-12),
        primary["permutation"]["at_least_observed"],
    )
    main_valid = a.notna() & b.notna()
    for i in (0, 3, 6):
        xx = average(acquisitions[i : i + 3], 2)
        point(
            *arrays(xx, b, main_valid), expected["infant_windows"][f"{i + 6}-{i + 8}"]
        )
    old, near, end = (
        average(acquisitions[-3:], 2),
        average(bimanual[:3], 2),
        average(bimanual[-3:], 2),
    )
    common = main_valid & old.notna() & near.notna() & end.notna()
    c = expected["common_late_prediction"]
    fits = []
    for inputs, tag in [(old, "months12_14"), (near, "months18_20")]:
        args = arrays(inputs, end, common)
        point(*args, c[tag])
        fits.append(literal_draws(*args)[1])
    equal(np.percentile(fits[0] - fits[1], [2.5, 97.5]), c["difference_bootstrap95"])
    doc = ET.parse(source / "2013-table4.xml")
    table = next(
        el for el in doc.iter("table-wrap") if el.findtext("label") == "Table 4"
    )
    pairs = []
    for row in table.iter("tr"):
        cells = row.findall("td")
        if len(cells) == 4:
            pairs.append(
                [
                    float("".join(el.itertext()).split("(")[0]) * 0.02 - 1
                    for el in cells[2:]
                ]
            )
    early, late = np.array(pairs).T
    published = json.loads((output / "archive_comparison.json").read_text())
    equal(len(early), published["children_in_table"])
    equal(correlation(early, late), published["table_correlation"])
    coef = np.linalg.lstsq(np.column_stack([np.ones(len(x)), x]), y, rcond=None)[0]
    for k, z in [
        ("training_mean", np.repeat(np.mean(y), len(early))),
        ("carry_forward", early),
        ("primary_cohort_fit", coef[0] + coef[1] * early),
    ]:
        equal(np.sqrt(np.mean((z - late) ** 2)), published["errors"][k]["rmse"])
        equal(np.abs(z - late).mean(), published["errors"][k]["mae"])
    return {
        "status": "PASS",
        "distinct_numeric_comparisons": ncheck,
        "primary_children": len(w),
        "held_out_wave_assignments": 3,
        "bootstrap_draws_per_contrast": 10000,
        "permuted_wave_preserving_linkages": 10000,
        "earlier_published_table_rows": len(early),
        "method": "Separate projected-column join, least-squares predictions and explicit participant residuals for all resamples.",
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("results", type=Path)
    opts = p.parse_args()
    verified = check(opts.source, opts.results)
    (opts.results / "verification.json").write_text(
        json.dumps(verified, indent=2) + "\n"
    )
    print(json.dumps(verified))

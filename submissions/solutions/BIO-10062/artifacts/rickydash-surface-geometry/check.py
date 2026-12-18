"""Independently read the original table and fit explicit weighted residuals to each trace."""

import argparse
import json
from pathlib import Path
import re
import xml.etree.ElementTree as ET

import numpy as np
import pandas as pd
from scipy.optimize import brentq


def verify(source, output):
    want = json.loads((output / "results.json").read_text())
    df = pd.read_csv(
        source / "measurements.csv",
        sep=";",
        usecols=[
            "Image ID",
            "Station",
            "Morphotype",
            "Mesh size (cm)",
            "Number of openings",
            "O/S",
        ],
    )
    station = df["Station"].to_numpy()
    morph = df["Morphotype"].to_numpy()
    photo = (
        df["Image ID"].str.extract(r"IMG_(\d+)", expand=False).astype(int).to_numpy()
    )
    x = np.log(df["Mesh size (cm)"].to_numpy())
    y = np.log(df["Number of openings"].to_numpy())
    sites = sorted(set(station))
    shapes = sorted(set(morph))
    numeric = 0

    def match(a, b, tol=5e-11):
        nonlocal numeric
        np.testing.assert_allclose(a, b, atol=tol, rtol=0)
        numeric += int(np.size(a))

    match(len(df), want["source_traces"])
    match(len(set(zip(station, photo))), want["distinct_photos"])
    match(
        np.max(np.abs(df["Number of openings"] / df["Mesh size (cm)"] - df["O/S"])),
        want["ratio_max_abs_source_discrepancy"],
    )

    def fit_fe(mask):
        cells = sorted(set(zip(station[mask], morph[mask])))
        design = np.column_stack(
            [
                ((station[mask] == s) & (morph[mask] == m)).astype(float)
                for s, m in cells
            ]
            + [x[mask]]
        )
        return np.linalg.lstsq(design, y[mask], rcond=None)[0][-1]

    p = want["primary"]
    match(fit_fe(np.ones(len(x), bool)), p["pooled"])
    match([fit_fe(morph == c) for c in shapes], p["per_shape"])
    match([fit_fe(station == s) for s in sites], p["per_station"])
    centered_width = x.copy()
    for st in sites:
        for c in shapes:
            take = (station == st) & (morph == c)
            centered_width[take] -= x[take].mean()
    sd = np.linalg.norm(centered_width) / np.sqrt(len(x))
    reliability = fit_fe(np.ones(len(x), bool)) / 2
    post = want["posthoc_width_error"]
    match(sd, post["log_width_sd"])
    match(reliability, post["reliability_for_true_slope_two"])
    match(sd * np.sqrt(1 - reliability), post["required_log_width_error_sd"])
    # Reconstruct the paper's stated aggregates using all original table rows.
    source_doc = ET.parse(source / "original.xml")
    table = next(
        t for t in source_doc.iter("table-wrap") if t.findtext("label") == "Table 2"
    )
    published = []
    for tr in table.findall(".//tbody/tr"):
        cells = ["".join(td.itertext()).strip() for td in tr.findall("td")]
        i = next(i for i, el in enumerate(cells) if el in ("PM1", "PM2"))
        published.append((int(cells[i][-1]), int(cells[i + 1]), float(cells[i + 2])))
    for j, (c, n, avg) in enumerate(published):
        field = ["Number of openings", "Mesh size (cm)", "O/S"][j // 2]
        values = df.loc[morph == c, field]
        match(len(values), n)
        match(np.floor(100 * np.mean(values)) / 100, avg)
    totals = want["context"]["survey_stations"]
    for row in totals:
        match(np.sum(station == row["station"]), row["traces"])

    # Whole-trace bootstrap weights, also allowing entire consecutive photo blocks.
    def weights(method, seed):
        rng = np.random.default_rng(seed)
        w = np.zeros((10000, len(x)), dtype=np.int16)
        for s in sites:
            local = station == s
            if method == "trace":
                for c in shapes:
                    take = local & (morph == c)
                    n = take.sum()
                    w[:, take] = rng.multinomial(n, np.repeat(1 / n, n), size=len(w))
            else:
                blocks = (photo[local] - 1) // int(method)
                labels = sorted(set(blocks))
                n = len(labels)
                sampled = rng.multinomial(n, np.repeat(1 / n, n), size=len(w))
                for j, k in enumerate(labels):
                    select = np.flatnonzero(local)[blocks == k]
                    w[:, select] = sampled[:, j, None]
        return w

    def predictions(w):
        cell_ids = []
        cx = []
        cy = []
        vx = []
        cov = []
        nn = []
        for s in sites:
            for c in shapes:
                cell_ids.append((s, c))
                ix = (station == s) & (morph == c)
                ww = w[:, ix]
                size = ww.sum(axis=1, keepdims=True)
                nn.append(size[:, 0])
                ax = np.sum(ww * x[ix], axis=1, keepdims=True) / size
                by = np.sum(ww * y[ix], axis=1, keepdims=True) / size
                centered = x[ix] - ax
                cx.append(ax[:, 0])
                cy.append(by[:, 0])
                vx.append(np.sum(ww * centered**2, axis=1) / size[:, 0])
                cov.append(np.sum(ww * centered * (y[ix] - by), axis=1) / size[:, 0])
        vx, cov, cx, cy, num = map(np.asarray, (vx, cov, cx, cy, nn))
        aggregate = (num * cov).sum(axis=0) / (num * vx).sum(axis=0)
        allclasses = cov.sum(axis=0) / vx.sum(axis=0)
        perclass = [
            (num[i::2] * cov[i::2]).sum(axis=0) / (num[i::2] * vx[i::2]).sum(axis=0)
            for i in range(2)
        ]
        decomp = {k: [] for k in ("constant", "linear_size", "area", "free")}
        bs = []
        for s in sites:
            train = np.array([ss != s for ss, _ in cell_ids])
            test = station == s
            beta = cov[train].sum(axis=0) / vx[train].sum(axis=0)
            bs.append(beta)
            for k, b in [
                ("constant", np.zeros(len(w))),
                ("linear_size", np.ones(len(w))),
                ("area", np.full(len(w), 2.0)),
                ("free", beta),
            ]:
                preds = np.empty((len(w), int(test.sum())))
                for c in shapes:
                    chosen = train & np.array([cc == c for _, cc in cell_ids])
                    a = (cy[chosen] - b * cx[chosen]).mean(axis=0)
                    subs = morph[test] == c
                    preds[:, subs] = a[:, None] + b[:, None] * x[test][subs]
                loss = np.sum(w[:, test] * (y[test] - preds) ** 2, axis=1) / w[
                    :, test
                ].sum(axis=1)
                decomp[k].append(loss)
        decomp = {k: np.array(v).T for k, v in decomp.items()}
        gain = np.sqrt(decomp["area"].mean(axis=1)) - np.sqrt(
            decomp["free"].mean(axis=1)
        )
        return aggregate, allclasses, perclass, decomp, bs, gain

    w = np.ones((1, len(x)))
    _, balanced, _, details, beta, gain = predictions(w)
    match(balanced[0], p["balanced"])
    match(np.ravel(beta), p["training_slopes"])
    match(gain[0], p["area_minus_free"])
    for k, v in details.items():
        match(np.sqrt(v[0]), p["station_rmse"][k])
        match(np.sqrt(v.mean()), p["heldout"][k])
        match(
            np.sqrt(v[0] @ [np.mean(station == s) for s in sites]),
            p["specimen_weighted"][k],
        )
    for idx, method in enumerate(["trace", "50", "100"]):
        w = weights(method, 10062 + idx)
        valid = np.ones(len(w), bool)
        for s in sites:
            for c in shapes:
                valid &= w[:, (station == s) & (morph == c)].sum(axis=1) > 0
        record = want["bootstrap"][method]
        match(valid.sum(), record["accepted"])
        slope = []
        diff = []
        classes = []
        for begin in range(0, len(w), 192):
            part = w[begin : begin + 192][valid[begin : begin + 192]]
            b, _, bc, _, _, gain = predictions(part)
            slope.extend(b)
            diff.extend(gain)
            classes.extend(np.array(bc).T)
        match(np.percentile(slope, [2.5, 97.5]), record["slope95"])
        match(np.percentile(diff, [2.5, 97.5]), record["difference95"])
        match(np.percentile(classes, [2.5, 97.5], axis=0).T, record["shape_slope95"])
    # Solve the finite-hexagon objective from its derivative, then test the held-out rows.
    for row in want["finite_pm1"]["folds"]:
        s = row["station"]
        test = (station == s) & (morph == 1)
        wt = np.zeros(len(x))
        for site in sites:
            if site != s:
                take = (station == site) & (morph == 1)
                wt[take] = 1 / take.sum()
        dx = x.copy()
        dy = y.copy()
        for st in sites:
            sel = (station == st) & (morph == 1)
            dx[sel] -= np.mean(x[sel])
            dy[sel] -= np.mean(y[sel])
        beta = np.dot(wt * dx, dy) / np.dot(wt * dx, dx)
        for label, b in [("free_pm1", beta), ("area_pm1", 2), ("linear_pm1", 1)]:
            a = np.average(y - b * x, weights=wt)
            rmse = np.sqrt(np.mean((y[test] - a - b * x[test]) ** 2))
            match(rmse, row[label])
        for c in (0, 1):

            def residual(d):
                radius = np.exp(x) / (2 * d)
                opening = 3 * radius**2 + 3 * radius + c
                return np.log(opening) - y, (6 * radius**2 + 3 * radius) / opening

            def derivative(d):
                err, speed = residual(d)
                return wt @ (err * speed)

            d = brentq(derivative, 0.0001, 100)
            match(d, row[f"training_spacing_cm_center_{c}"], 3e-7)
            match(
                np.linalg.norm(residual(d)[0][test]) / np.sqrt(test.sum()),
                row[f"lattice_center_{c}"],
                3e-7,
            )
    return {
        "status": "PASS",
        "numeric_comparisons": numeric,
        "projected_source_rows": len(df),
        "independent_methods": "Direct design-matrix regression, explicit held-out specimen residuals, original published table means, finite-hexagon derivative root.",
        "bootstrap_attempts": 30000,
        "distinct_source_photos": want["distinct_photos"],
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("output", type=Path)
    a = p.parse_args()
    r = verify(a.source, a.output)
    (a.output / "verification.json").write_text(json.dumps(r, indent=2) + "\n")
    print(json.dumps(r))

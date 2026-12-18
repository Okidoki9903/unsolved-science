#!/usr/bin/env python3
"""Independent standard-library audit: original CSVs, Newick, scalar GLS, bootstrap.

Does not import the analysis or NumPy/Pandas/SciPy/Biopython. Optional --avonet
checks the selected cells by parsing original XLSX XML rather than openpyxl.
"""

import argparse, csv, gzip, hashlib, io, json, math, re, sys, time, zipfile
from pathlib import Path
from xml.etree import ElementTree as ET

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
OUTCOMES = ["log_prominence", "log_expansion"]
FLUID = {"Taeniopygia_guttata", "Zonotrichia_leucophrys"}
MAX_ERRORS = {}


def sha(p):
    with Path(p).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def rows(p):
    opener = gzip.open if str(p).endswith(".gz") else open
    with opener(p, "rt", newline="", encoding="utf-8-sig") as f:
        return list(csv.DictReader(f))


def mean(x):
    return math.fsum(x) / len(x)


def sd(x, ddof=1):
    m = mean(x)
    return math.sqrt(math.fsum((v - m) ** 2 for v in x) / (len(x) - ddof))


def check(a, b, label, tol=1e-9):
    error = abs(float(a) - float(b))
    MAX_ERRORS[label] = max(MAX_ERRORS.get(label, 0.0), error)
    assert error <= tol, (label, a, b, error, tol)


def transpose(a):
    return list(map(list, zip(*a)))


def mm(a, b):
    bt = transpose(b)
    return [[math.fsum(x * y for x, y in zip(ar, bc)) for bc in bt] for ar in a]


def inverse(a):
    n = len(a)
    m = [list(row) + [float(i == j) for j in range(n)] for i, row in enumerate(a)]
    for j in range(n):
        pivot = max(range(j, n), key=lambda k: abs(m[k][j]))
        m[j], m[pivot] = m[pivot], m[j]
        assert abs(m[j][j]) > 1e-13
        v = m[j][j]
        m[j] = [x / v for x in m[j]]
        for i in range(n):
            if i != j:
                v = m[i][j]
                if v:
                    m[i] = [a - v * b for a, b in zip(m[i], m[j])]
    return [r[n:] for r in m]


def betacf(a, b, x):
    qab = a + b
    qap = a + 1
    qam = a - 1
    c = 1.0
    d = 1 - qab * x / qap
    if abs(d) < 1e-300:
        d = 1e-300
    d = 1 / d
    h = d
    for m in range(1, 501):
        m2 = 2 * m
        aa = m * (b - m) * x / ((qam + m2) * (a + m2))
        d = 1 + aa * d
        c = 1 + aa / c
        if abs(d) < 1e-300:
            d = 1e-300
        if abs(c) < 1e-300:
            c = 1e-300
        d = 1 / d
        h *= d * c
        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
        d = 1 + aa * d
        c = 1 + aa / c
        if abs(d) < 1e-300:
            d = 1e-300
        if abs(c) < 1e-300:
            c = 1e-300
        d = 1 / d
        change = d * c
        h *= change
        if abs(change - 1) < 3e-14:
            return h
    raise AssertionError("Incomplete beta failed to converge")


def regbeta(a, b, x):
    if x == 0:
        return 0.0
    if x == 1:
        return 1.0
    bt = math.exp(
        math.lgamma(a + b)
        - math.lgamma(a)
        - math.lgamma(b)
        + a * math.log(x)
        + b * math.log1p(-x)
    )
    return (
        bt * betacf(a, b, x) / a
        if x < (a + 1) / (a + b + 2)
        else 1 - bt * betacf(b, a, 1 - x) / b
    )


def tcrit(df):
    lo = 0.0
    hi = 10.0
    for _ in range(80):
        t = (lo + hi) / 2
        cdf = 1 - 0.5 * regbeta(df / 2, 0.5, df / (df + t * t))
        if cdf < 0.975:
            lo = t
        else:
            hi = t
    return (lo + hi) / 2


def newick_cov(path, names):
    text = Path(path).read_text()
    transblock = re.search(r"\bTRANSLATE\s+(.*?);", text, re.I | re.S).group(1)
    translate = {
        k: v.strip("'") for k, v in re.findall(r"(\d+)\s+([^,;\s]+)", transblock)
    }
    nw = re.search(r"\bTREE\s+.*?=\s*(.*?);", text, re.I | re.S).group(1)
    nw = re.sub(r"\[.*?\]", "", nw)
    tokens = re.findall(r"[(),:]|[^\s(),:]+", nw)
    pos = 0
    counter = 0

    def parse():
        nonlocal pos, counter
        children = []
        name = None
        if tokens[pos] == "(":
            pos += 1
            children.append(parse())
            while tokens[pos] == ",":
                pos += 1
                children.append(parse())
            assert tokens[pos] == ")"
            pos += 1
        else:
            name = translate[tokens[pos]]
            pos += 1
        branch = 0.0
        if pos < len(tokens) and tokens[pos] == ":":
            pos += 1
            branch = float(tokens[pos])
            pos += 1
        counter += 1
        return {"id": counter, "name": name, "children": children, "branch": branch}

    root = parse()
    assert pos == len(tokens)
    paths = {}
    depths = {}

    def walk(node, depth, path):
        depths[node["id"]] = depth
        path = path + [node["id"]]
        if node["name"]:
            paths[node["name"]] = path
        for child in node["children"]:
            walk(child, depth + child["branch"], path)

    walk(root, 0.0, [])
    assert set(paths) == set(names)
    height = mean([depths[paths[n][-1]] for n in names])
    cov = []
    for a in names:
        row = []
        for b in names:
            shared = [x for x, y in zip(paths[a], paths[b]) if x == y][-1]
            row.append(1.0 if a == b else depths[shared] / height)
        cov.append(row)
    return cov, height


def matrix(data, features, mu, sigma):
    result = []
    for r in data:
        z = (r["log_mass"] - mu) / sigma
        result.append(
            [
                1.0
                if f == "intercept"
                else z
                if f == "z_log_mass"
                else z * z
                if f == "z_log_mass_squared"
                else r[f]
                for f in features
            ]
        )
    return result


def gls(x, y, cinv, intervals=False):
    xt = transpose(x)
    infoinv = inverse(mm(xt, mm(cinv, x)))
    beta = mm(infoinv, mm(xt, mm(cinv, y)))
    fitted = mm(x, beta)
    residual = [[a - b for a, b in zip(yr, fr)] for yr, fr in zip(y, fitted)]
    alpha = mm(cinv, residual)
    if not intervals:
        return beta, alpha, None, None
    n = len(x)
    p = len(x[0])
    s2 = [
        math.fsum(r[j] * a[j] for r, a in zip(residual, alpha)) / (n - p)
        for j in range(2)
    ]
    se = [[math.sqrt(infoinv[i][i] * s2[j]) for j in range(2)] for i in range(p)]
    return beta, alpha, se, tcrit(n - p)


def xlsx_check(path, focal):
    ns = {"s": "http://schemas.openxmlformats.org/spreadsheetml/2006/main"}
    with zipfile.ZipFile(path) as z:
        strings = []
        with z.open("xl/sharedStrings.xml") as f:
            for _, e in ET.iterparse(f, events=["end"]):
                if e.tag.endswith("}si"):
                    strings.append(
                        "".join(t.text or "" for t in e.iter("{" + ns["s"] + "}t"))
                    )
                    e.clear()
        workbook = ET.fromstring(z.read("xl/workbook.xml"))
        rel = ET.fromstring(z.read("xl/_rels/workbook.xml.rels"))
        sheet = [
            e
            for e in workbook.findall("s:sheets/s:sheet", ns)
            if e.attrib["name"] == "AVONET1_BirdLife"
        ][0]
        rid = sheet.attrib[
            "{http://schemas.openxmlformats.org/officeDocument/2006/relationships}id"
        ]
        target = [e.attrib["Target"] for e in rel if e.attrib["Id"] == rid][0]
        member = target.lstrip("/") if target.startswith("/") else "xl/" + target
        requested = {int(r["source_Excel_row"]): r for r in focal}
        header = None
        matched = 0
        with z.open(member) as f:
            for _, e in ET.iterparse(f, events=["end"]):
                if not e.tag.endswith("}row"):
                    continue
                rn = int(e.attrib["r"])
                values = {}
                if rn == 1 or rn in requested:
                    for cell in e.findall("s:c", ns):
                        value = cell.find("s:v", ns)
                        v = value.text if value is not None else ""
                        if cell.attrib.get("t") == "s":
                            v = strings[int(v)]
                        elif cell.attrib.get("t") == "inlineStr":
                            v = "".join(cell.itertext())
                        col = re.match(r"[A-Z]+", cell.attrib["r"]).group()
                        values[col] = v
                    if rn == 1:
                        header = {v: k for k, v in values.items()}
                    else:
                        r = requested[rn]
                        for field in ["Species1", "Order1", "Mass.Source"]:
                            assert values[header[field]].strip() == r[field], (
                                rn,
                                field,
                            )
                        check(
                            values[header["Mass"]],
                            r["Mass"],
                            "original_XLSX_mass",
                            1e-12,
                        )
                        matched += 1
                e.clear()
                if rn > max(requested):
                    break
    assert matched == 44
    return {
        "matched_original_rows": matched,
        "matched_fields_per_row": ["Species1", "Order1", "Mass.Source", "Mass"],
        "parser": "stdlib zipfile + streaming ElementTree; no openpyxl/pandas",
    }


def main():
    root = Path(__file__).resolve().parent
    ap = argparse.ArgumentParser()
    ap.add_argument("--input-dir", type=Path, default=root / "input")
    ap.add_argument("--results", type=Path, default=root / "results")
    ap.add_argument("--supplement", type=Path)
    ap.add_argument("--avonet", type=Path)
    ap.add_argument("--receipt", type=Path, default=root / "verification_receipt.json")
    a = ap.parse_args()
    start = time.monotonic()
    result = json.loads((a.results / "results.json").read_text())
    assert result["model_features"] == MODELS
    for f, h in result["source_hashes"].items():
        assert sha(a.input_dir / f) == h
    assert result["script_sha256"] == sha(root / "analyze_lso.py")
    archivechecks = {}
    manifest = json.loads((a.input_dir / "extraction_manifest.json").read_text())
    if a.supplement:
        assert sha(a.supplement) == manifest["original_supplement"]["sha256"]
        assert (
            hashlib.md5(a.supplement.read_bytes()).hexdigest()
            == manifest["original_supplement"]["md5"]
        )
        with zipfile.ZipFile(a.supplement) as z:
            for r in manifest["extracted_unchanged_members"]:
                assert (
                    z.read(r["original_member"])
                    == (a.input_dir / r["file"]).read_bytes()
                )
        archivechecks["supplement_original_hash_and_four_unchanged_members"] = True
    focal = rows(a.input_dir / "avonet_focal.csv")
    if a.avonet:
        assert sha(a.avonet) == manifest["original_AVONET"]["sha256"]
        archivechecks["original_AVONET_XML_cells"] = xlsx_check(a.avonet, focal)
    areas = rows(a.input_dir / "raw_areas.csv")
    authored = rows(a.input_dir / "authored_metrics.csv")
    replayed = {}
    speciesgroups = {}
    outputspec = {
        r["specimen"]: r for r in rows(a.results / "specimen_metric_replay.csv")
    }
    assert len(authored) == len(outputspec) == 67
    for r0 in authored:
        r = {k: v.strip() for k, v in r0.items()}
        values = [float(q[r["Row"]]) for q in areas if q[r["Row"]].strip()]
        peak = max(range(len(values)), key=values.__getitem__)
        central = values[peak - 5 : peak + 6]
        assert len(central) == 11
        running = [mean(central[max(0, i - 1) : min(11, i + 2)]) for i in range(11)]
        p = sd([v / m for v, m in zip(central, running)])
        e = max(running) / mean([values[0], values[-1]])
        check(p, r["LSTC"], "authored_metric_rounding", 1e-9)
        check(e, r["ExRat"], "authored_metric_rounding", 1e-9)
        check(p, outputspec[r["Row"]]["prominence"], "raw_metric_replay", 1e-12)
        check(e, outputspec[r["Row"]]["expansion"], "raw_metric_replay", 1e-12)
        assert int(outputspec[r["Row"]]["peak_index_1based"]) == peak + 1
        d = {
            "prominence": p,
            "expansion": e,
            **{k: int(r[k] == "yes") for k in ["Perching", "Terrestrial"]},
        }
        speciesgroups.setdefault(r["Epithet"], []).append(d)
    masses = {r["Epithet"]: r for r in focal}
    species = []
    outputspecies = {r["Epithet"]: r for r in rows(a.results / "species_analysis.csv")}
    for name, group in sorted(speciesgroups.items()):
        m = masses[name]
        r = {
            "Epithet": name,
            "Order1": m["Order1"],
            "log_mass": math.log(float(m["Mass"])),
            "Perching": group[0]["Perching"],
            "Terrestrial": group[0]["Terrestrial"],
        }
        for k in ["prominence", "expansion"]:
            value = mean([q[k] for q in group])
            r["log_" + k] = math.log(value)
            check(value, outputspecies[name][k], "species_averages", 1e-12)
        assert int(outputspecies[name]["n_specimens"]) == len(group)
        species.append(r)
    assert len(species) == 44
    cov, height = newick_cov(
        a.input_dir / "phylogeny.nex", [r["Epithet"] for r in species]
    )
    check(height, result["phylogeny"]["mean_tip_height"], "tree_height", 1e-12)
    covcsv = rows(a.results / "brownian_covariance.csv")
    for i, row in enumerate(covcsv):
        assert row["Epithet"] == species[i]["Epithet"]
        for j, r in enumerate(species):
            check(cov[i][j], row[r["Epithet"]], "independent_tree_covariance", 1e-12)
    predrows = rows(a.results / "heldout_predictions.csv")
    pred = {
        (r["dataset"], float(r["lambda"]), r["model"], r["Epithet"]): r
        for r in predrows
    }
    assert len(pred) == len(predrows) == 1044
    summary = {
        (r["dataset"], float(r["lambda"]), r["model"]): r
        for r in rows(a.results / "heldout_metrics.csv")
    }
    fits = {
        (r["dataset"], float(r["lambda"]), r["model"]): r for r in result["global_fits"]
    }
    losses = {}
    orders = sorted({r["Order1"] for r in species})
    for dataset, sub, lams in [
        ("all_species", species, [0.0, 0.5, 1.0]),
        (
            "exclude_fluid_preserved",
            [r for r in species if r["Epithet"] not in FLUID],
            [1.0],
        ),
    ]:
        indices = [
            next(i for i, q in enumerate(species) if q["Epithet"] == r["Epithet"])
            for r in sub
        ]
        n = len(sub)
        y = [[r[k] for k in OUTCOMES] for r in sub]
        groups = sorted({r["Order1"] for r in sub})
        for lam in lams:
            c = [
                [
                    (1 - lam) * float(i == j) + lam * cov[indices[i]][indices[j]]
                    for j in range(n)
                ]
                for i in range(n)
            ]
            cinv = inverse(c)
            mu = mean([r["log_mass"] for r in sub])
            sigma = sd([r["log_mass"] for r in sub], 0)
            for model, features in MODELS.items():
                x = matrix(sub, features, mu, sigma)
                beta, _, se, crit = gls(x, y, cinv, True)
                published = fits[(dataset, lam, model)]
                for j, out in enumerate(OUTCOMES):
                    for i, feature in enumerate(features):
                        check(
                            beta[i][j],
                            published["coefficients"][out][feature],
                            "independent_GLS_coefficient",
                        )
                        interval = published["conditional_GLS_95pct_intervals"][out][
                            feature
                        ]
                        check(
                            beta[i][j] - crit * se[i][j],
                            interval[0],
                            "independent_GLS_interval",
                        )
                        check(
                            beta[i][j] + crit * se[i][j],
                            interval[1],
                            "independent_GLS_interval",
                        )
            accumulated = {m: [] for m in MODELS}
            for order in groups:
                train = [i for i, r in enumerate(sub) if r["Order1"] != order]
                test = [i for i, r in enumerate(sub) if r["Order1"] == order]
                tr = [sub[i] for i in train]
                te = [sub[i] for i in test]
                yt = [y[i] for i in train]
                ci = inverse([[c[i][j] for j in train] for i in train])
                cross = [[c[i][j] for j in train] for i in test]
                mu = mean([r["log_mass"] for r in tr])
                sigma = sd([r["log_mass"] for r in tr], 0)
                ysd = [sd([r[j] for r in yt]) for j in range(2)]
                for model, features in MODELS.items():
                    beta, alpha, _, _ = gls(matrix(tr, features, mu, sigma), yt, ci)
                    predfixed = mm(matrix(te, features, mu, sigma), beta)
                    correction = mm(cross, alpha)
                    for pos, index in enumerate(test):
                        r = sub[index]
                        published = pred[(dataset, lam, model, r["Epithet"])]
                        assert published["heldout_order"] == order and int(
                            published["n_training_species"]
                        ) == len(train)
                        err = []
                        scaled = []
                        for j, out in enumerate(OUTCOMES):
                            prediction = predfixed[pos][j] + correction[pos][j]
                            check(
                                prediction,
                                published["predicted_" + out],
                                "independent_heldout_prediction",
                            )
                            check(
                                ysd[j],
                                published["training_SD_" + out],
                                "training_only_scaling",
                                1e-12,
                            )
                            err.append(prediction - y[index][j])
                            scaled.append((err[-1] / ysd[j]) ** 2)
                        joint = mean(scaled)
                        check(
                            joint,
                            published["joint_standardized_squared_error"],
                            "heldout_loss",
                        )
                        accumulated[model].append((r["Epithet"], err, joint))
            for model, values in accumulated.items():
                s = summary[(dataset, lam, model)]
                check(
                    math.sqrt(mean([v[2] for v in values])),
                    s["joint_standardized_RMSE"],
                    "heldout_summary",
                )
                for j, out in enumerate(OUTCOMES):
                    check(
                        math.sqrt(mean([v[1][j] ** 2 for v in values])),
                        s["RMSE_" + out],
                        "heldout_summary",
                    )
                    check(
                        mean([abs(v[1][j]) for v in values]),
                        s["MAE_" + out],
                        "heldout_summary",
                    )
                if dataset == "all_species":
                    byname = {v[0]: v for v in values}
                    losses[(lam, model, "joint")] = [
                        byname[r["Epithet"]][2] for r in species
                    ]
                    for j, out in enumerate(OUTCOMES):
                        losses[(lam, model, out)] = [
                            byname[r["Epithet"]][1][j] ** 2 for r in species
                        ]
    draws = rows(a.results / "bootstrap_order_draws.csv.gz")
    boots = rows(a.results / "conditional_order_bootstrap.csv.gz")
    assert len(draws) == len(boots) == 5000
    indexgroups = [
        [i for i, r in enumerate(species) if r["Order1"] == o] for o in orders
    ]
    quantiles = {k: [] for k in boots[0]}
    for draw, row in zip(draws, boots):
        groups = [int(draw[f"draw_{i}"]) for i in range(25)]
        assert len(groups) == 25 and all(0 <= g < 25 for g in groups)
        selected = [i for g in groups for i in indexgroups[g]]
        for lam in [0.0, 0.5, 1.0]:
            for model in [
                "mass_quadratic_perch",
                "mass_quadratic_terrestrial",
                "mass_quadratic_both",
            ]:
                for out in ["joint", *OUTCOMES]:
                    key = f"lambda{lam:g}_{model}_{out}_RMSE_gain"
                    gain = math.sqrt(
                        mean(
                            [losses[(lam, "mass_quadratic", out)][i] for i in selected]
                        )
                    ) - math.sqrt(
                        mean([losses[(lam, model, out)][i] for i in selected])
                    )
                    check(gain, row[key], "independent_bootstrap_loss")
                    quantiles[key].append(gain)
    for key, values in quantiles.items():
        values.sort()
        for j, q in enumerate([0.025, 0.975]):
            position = (len(values) - 1) * q
            left = int(position)
            quantile = values[left] + (position - left) * (
                values[left + 1] - values[left]
            )
            check(
                quantile,
                result["conditional_frozen_prediction_order_bootstrap_95pct_intervals"][
                    key
                ][j],
                "independent_bootstrap_interval",
            )
    receipt = {
        "problem_id": "BIO-10089",
        "status": "PASS",
        "method": "Separate standard-library implementation; scalar pivoted Gauss-Jordan GLS, independent Newick parser, incomplete-beta Student-t intervals, raw CSV and optional original XLSX XML reads; no imports from analysis",
        "checked_specimens": 67,
        "checked_species": 44,
        "checked_covariance_entries": 1936,
        "checked_heldout_prediction_rows": len(predrows),
        "checked_global_fits": len(fits),
        "checked_heldout_summaries": len(summary),
        "checked_bootstrap_replicates": 5000,
        "checked_bootstrap_values": 5000 * 27,
        "checked_bootstrap_interval_endpoints": 54,
        "maximum_absolute_errors": MAX_ERRORS,
        "original_archive_checks": archivechecks,
        "input_sha256": {
            f: sha(a.input_dir / f)
            for f in [
                "raw_areas.csv",
                "authored_metrics.csv",
                "phylogeny.nex",
                "avonet_focal.csv",
            ]
        },
        "analysis_sha256": sha(root / "analyze_lso.py"),
        "verifier_sha256": sha(__file__),
        "results_sha256": sha(a.results / "results.json"),
        "python": sys.version,
        "runtime_seconds": time.monotonic() - start,
        "limits": "Independent numerical audit of an observational anatomy benchmark, not independent biological replication or a functional test.",
    }
    a.receipt.write_text(json.dumps(receipt, indent=2, allow_nan=False) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()

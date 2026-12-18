#!/usr/bin/env python3
"""Independent stdlib-only XML, normal-equation, prediction and contrast audit."""

from pathlib import Path
from collections import defaultdict
import argparse, csv, gzip, hashlib, json, math, zipfile
from xml.etree import ElementTree as ET

NS = {"s": "http://schemas.openxmlformats.org/spreadsheetml/2006/main"}
FEATURES = {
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


def sha(p):
    with Path(p).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def workbook_rows(path):
    with zipfile.ZipFile(path) as z:
        book = ET.fromstring(z.read("xl/workbook.xml"))
        sheet = book.find("s:sheets/s:sheet", NS)
        assert sheet.attrib["name"] == "temperature"
        rid = sheet.attrib[
            "{http://schemas.openxmlformats.org/officeDocument/2006/relationships}id"
        ]
        rels = ET.fromstring(z.read("xl/_rels/workbook.xml.rels"))
        target = next(r.attrib["Target"] for r in rels if r.attrib["Id"] == rid)
        target = target.lstrip("/") if target.startswith("/") else "xl/" + target
        strings = []
        if "xl/sharedStrings.xml" in z.namelist():
            for item in ET.fromstring(z.read("xl/sharedStrings.xml")).findall(
                "s:si", NS
            ):
                strings.append(
                    "".join(t.text or "" for t in item.iterfind(".//s:t", NS))
                )
        rows = []
        for row in ET.fromstring(z.read(target)).findall("s:sheetData/s:row", NS):
            cells = {}
            for c in row.findall("s:c", NS):
                letters = "".join(x for x in c.attrib["r"] if x.isalpha())
                index = 0
                for x in letters:
                    index = index * 26 + ord(x) - 64
                val = c.find("s:v", NS)
                kind = c.attrib.get("t")
                if kind == "s":
                    value = strings[int(val.text)] if val is not None else None
                elif kind == "inlineStr":
                    value = "".join(t.text or "" for t in c.iterfind(".//s:t", NS))
                elif val is None or val.text is None:
                    value = None
                else:
                    try:
                        value = float(val.text)
                    except ValueError:
                        value = val.text
                cells[index - 1] = value
            rows.append(cells)
        headers = [rows[0][i] for i in range(max(rows[0]) + 1)]
        return [
            {name: row.get(i) for i, name in enumerate(headers)}
            for row in rows[1:]
            if row
        ]


def avg(xs):
    return math.fsum(xs) / len(xs)


def design(row, features):
    return [
        1.0
        if f == "intercept"
        else float(row["eggshell.color"] == f[6:])
        if f.startswith("class_")
        else float(row[f])
        for f in features
    ]


def solve(x, y):
    # Independent normal equations with scalar math.fsum and pivoted elimination.
    n = len(x[0])
    a = [
        [math.fsum(row[i] * row[j] for row in x) for j in range(n)]
        + [math.fsum(row[i] * v for row, v in zip(x, y))]
        for i in range(n)
    ]
    for i in range(n):
        pivot = max(range(i, n), key=lambda j: abs(a[j][i]))
        a[i], a[pivot] = a[pivot], a[i]
        assert abs(a[i][i]) > 1e-12
        v = a[i][i]
        a[i] = [z / v for z in a[i]]
        for j in range(n):
            if j == i:
                continue
            v = a[j][i]
            a[j] = [z - v * w for z, w in zip(a[j], a[i])]
    return [a[i][-1] for i in range(n)]


def close(a, b, tol=2e-10):
    assert abs(a - b) < tol, (a, b)


def metrics(y, p):
    return {
        "n": len(y),
        "rmse": math.sqrt(avg([(a - b) ** 2 for a, b in zip(y, p)])),
        "mae": avg([abs(a - b) for a, b in zip(y, p)]),
        "bias_prediction_minus_observed": avg([b - a for a, b in zip(y, p)]),
    }


def quantile(x, q):
    x = sorted(x)
    at = (len(x) - 1) * q
    i = int(at)
    f = at - i
    return x[i] if f == 0 else x[i] * (1 - f) + x[i + 1] * f


def main():
    root = Path(__file__).resolve().parent
    ap = argparse.ArgumentParser()
    ap.add_argument("--bundle", type=Path, default=root)
    ap.add_argument("--archive", type=Path)
    opts = ap.parse_args()
    root = opts.bundle
    r = json.loads((root / "results/results.json").read_text())
    rows = workbook_rows(root / "input/Dataset4.xlsx")
    assert len(rows) == 186 and len({x["id"] for x in rows}) == 138
    sun = {
        x["id"]: x
        for x in rows
        if x["trial"] == "incubation" and x["species"] == "chicken"
    }
    dark = {
        x["id"]: x
        for x in rows
        if x["trial"] == "darkroom" and x["species"] == "chicken"
    }
    test = sorted(
        [x for x in rows if x["trial"] == "ambient" and x["species"] == "chicken"],
        key=lambda x: x["id"],
    )
    assert (
        set(sun) == set(dark)
        and len(sun) == 48
        and len(test) == 44
        and not set(sun) & {x["id"] for x in test}
    )
    train = [sun[i] for i in sorted(sun)]
    y = [row["temp.diff"] - dark[row["id"]]["temp.diff"] for row in train]
    yt = [row["temp.diff"] for row in test]
    for row in train:
        for col in ["brightness", "mass", "colour", "eggshell.color"]:
            assert row[col] == dark[row["id"]][col]
    predcsv = list(
        csv.DictReader((root / "results/heldout_chicken_predictions.csv").open())
    )
    assert [x["id"] for x in predcsv] == [x["id"] for x in test]
    coefficient_checks = 0
    prediction_checks = 0
    metric_checks = 0
    independent_coefs = {}
    for model, features in FEATURES.items():
        x = [design(row, features) for row in train]
        coef = solve(x, y)
        independent_coefs[model] = coef
        for name, v in zip(features, coef):
            close(v, r["models"][model]["coefficients"][name])
            coefficient_checks += 1
        pred = [
            math.fsum(v * b for v, b in zip(design(row, features), coef))
            for row in test
        ]
        for row, p in zip(predcsv, pred):
            close(float(row["prediction_" + model]), p)
            prediction_checks += 1
        for k, v in metrics(yt, pred).items():
            close(v, r["models"][model]["heldout_chicken_metrics"][k])
            metric_checks += 1
    for label, ys in [
        ("sun", [x["temp.diff"] for x in train]),
        ("darkroom", [dark[x["id"]]["temp.diff"] for x in train]),
        ("paired_sun_minus_darkroom", y),
    ]:
        coef = solve([design(row, FEATURES["brightness"]) for row in train], ys)
        for a, b in zip(
            coef, r["training_brightness_partial_effects"][label]["coefficients"]
        ):
            close(a, b)
            coefficient_checks += 1
    crosschecks = 0
    for cohort in r["non_chicken_extrapolation"]:
        td = [
            row
            for row in rows
            if row["species"] == cohort["species"] and row["trial"] == "ambient"
        ]
        assert len(td) == 11
        for model in ["mass_only", "brightness", "brightness_colour"]:
            coef = independent_coefs[model]
            features = FEATURES[model]
            pred = [
                math.fsum(v * b for v, b in zip(design(row, features), coef))
                for row in td
            ]
            for k, v in metrics([row["temp.diff"] for row in td], pred).items():
                close(v, cohort["models"][model][k])
                crosschecks += 1
    # Raw internal/surface observations remain paired in this independent contrast.
    core = list(csv.DictReader((root / "input/Dataset6.csv").open()))
    assert len(core) == len({x["egg.id"] for x in core}) == 24
    points = r["interior_surface_check"]["time_stratified_contrasts"]
    counts = 0
    for point in points:
        time = point["time_minutes"]
        b = [x for x in core if float(x["time"]) == time and x["color"] == "brown"]
        w = [x for x in core if float(x["time"]) == time and x["color"] == "white"]
        assert len(b) == len(w) == 3
        for source, name in [
            ("interior", "interior_brown_minus_white"),
            ("exterior", "surface_brown_minus_white"),
        ]:
            contrast = avg([float(x[source]) for x in b]) - avg(
                [float(x[source]) for x in w]
            )
            close(contrast, point[name])
            counts += 1
        direct = avg([float(x["exterior"]) - float(x["interior"]) for x in b]) - avg(
            [float(x["exterior"]) - float(x["interior"]) for x in w]
        )
        close(direct, point["surface_minus_interior_colour_contrast"])
        counts += 1
    for out, col in [
        ("equal_time_mean_interior_contrast", "interior_brown_minus_white"),
        ("equal_time_mean_surface_contrast", "surface_brown_minus_white"),
        (
            "equal_time_mean_surface_minus_interior_contrast",
            "surface_minus_interior_colour_contrast",
        ),
    ]:
        close(avg([p[col] for p in points]), r["interior_surface_check"][out])
        counts += 1
    with gzip.open(root / "results/conditional_bootstrap.csv.gz", "rt") as f:
        boot = list(csv.DictReader(f))
    assert len(boot) == r["bootstrap_replicates"] == 5000
    qchecks = 0
    for col, ci in r["conditional_stratified_egg_bootstrap_95pct_intervals"].items():
        v = [float(x[col]) for x in boot]
        for q, value in zip([0.025, 0.975], ci):
            close(quantile(v, q), value)
            qchecks += 1
    assert r["script_sha256"] == sha(Path(__file__).with_name("analyze_thermal.py"))
    assert r["source"]["Dataset4_sha256"] == sha(root / "input/Dataset4.xlsx") and r[
        "source"
    ]["Dataset6_sha256"] == sha(root / "input/Dataset6.csv")
    archive = False
    if opts.archive:
        with opts.archive.open("rb") as f:
            assert (
                hashlib.file_digest(f, "md5").hexdigest()
                == "5467885f49ae4eb2ce6b3523c58b0108"
            )
        assert opts.archive.stat().st_size == 2111627
        archive = True
    filechecks = 0
    if (root / "repro.json").exists():
        for item in json.loads((root / "repro.json").read_text())["files"]:
            assert sha(root / item["path"]) == item["sha256"], item["path"]
            filechecks += 1
    print(
        json.dumps(
            {
                "passed": True,
                "independent_XLSX_XML_rows": len(rows),
                "paired_training_eggs": len(train),
                "id_disjoint_heldout_chickens": len(test),
                "scalar_normal_equation_coefficients_checked": coefficient_checks,
                "heldout_predictions_checked": prediction_checks,
                "heldout_metric_fields_checked": metric_checks,
                "non_chicken_metric_fields_checked": crosschecks,
                "core_contrasts_checked": counts,
                "bootstrap_quantile_bounds_checked": qchecks,
                "original_source_archive_md5_checked": archive,
                "deliverable_file_hashes_checked": filechecks,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()

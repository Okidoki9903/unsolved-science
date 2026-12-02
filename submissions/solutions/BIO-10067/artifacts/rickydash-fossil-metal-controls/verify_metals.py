#!/usr/bin/env python3
"""Stdlib-only source XML and scalar classifier audit; no analysis-code imports."""

from pathlib import Path
from itertools import combinations
from collections import defaultdict
from xml.etree import ElementTree as ET
import argparse, csv, gzip, hashlib, json, math, zipfile

NS = {"s": "http://schemas.openxmlformats.org/spreadsheetml/2006/main"}
CLASSES = {
    "Dicentrachus labrax": 1,
    "Loligo vulgaris": 0,
    "Octopus vulgaris": 0,
    "Petromyzon marinus": 1,
}


def mean(x):
    return math.fsum(x) / len(x)


def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def close(a, b):
    assert abs(a - b) < 2e-8 * max(1, abs(a), abs(b)), (a, b)


def sheet(path, name):
    with zipfile.ZipFile(path) as z:
        strings = []
        if "xl/sharedStrings.xml" in z.namelist():
            strings = [
                "".join(x.text or "" for x in si.findall(".//s:t", NS))
                for si in ET.fromstring(z.read("xl/sharedStrings.xml")).findall(
                    "s:si", NS
                )
            ]
        workbook = ET.fromstring(z.read("xl/workbook.xml"))
        item = next(
            x
            for x in workbook.findall("s:sheets/s:sheet", NS)
            if x.attrib["name"] == name
        )
        rid = item.attrib[
            "{http://schemas.openxmlformats.org/officeDocument/2006/relationships}id"
        ]
        rels = ET.fromstring(z.read("xl/_rels/workbook.xml.rels"))
        target = next(x.attrib["Target"] for x in rels if x.attrib["Id"] == rid)
        target = target.lstrip("/") if target.startswith("/") else "xl/" + target
        rows = {}
        for row in ET.fromstring(z.read(target)).findall("s:sheetData/s:row", NS):
            cells = {}
            for c in row.findall("s:c", NS):
                letters = "".join(v for v in c.attrib["r"] if v.isalpha())
                idx = 0
                for v in letters:
                    idx = idx * 26 + ord(v) - 64
                value = c.find("s:v", NS)
                typ = c.attrib.get("t")
                if typ == "s":
                    v = strings[int(value.text)] if value is not None else None
                elif typ == "inlineStr":
                    v = "".join(x.text or "" for x in c.findall(".//s:t", NS))
                elif value is None or value.text is None:
                    v = None
                else:
                    try:
                        v = float(value.text)
                    except ValueError:
                        v = value.text
                cells[idx - 1] = v
            rows[int(row.attrib["r"])] = cells
        return rows


def encode(raw, name):
    x = [math.log10(v) for v in raw]
    if name == "log_absolute4":
        return x
    if name == "log_Cu_Zn":
        return [x[2] - x[3]]
    if name == "log_ratios2":
        return [x[2] - x[3], x[0] - x[1]]
    m = mean(x)
    assert name == "centred_log_ratios4"
    return [v - m for v in x]


def avg_vectors(rows):
    return [mean(list(col)) for col in zip(*rows)]


def linear_solve(mat, vec):
    n = len(vec)
    a = [list(row) + [v] for row, v in zip(mat, vec)]
    for i in range(n):
        p = max(range(i, n), key=lambda j: abs(a[j][i]))
        a[i], a[p] = a[p], a[i]
        assert abs(a[i][i]) > 1e-12
        value = a[i][i]
        a[i] = [v / value for v in a[i]]
        for j in range(n):
            if i != j:
                value = a[j][i]
                a[j] = [v - value * w for v, w in zip(a[j], a[i])]
    return [a[i][-1] for i in range(n)]


def prediction(x, y, target, model):
    p = len(x[0])
    mu = avg_vectors(x)
    sd = [math.sqrt(mean([(row[j] - mu[j]) ** 2 for row in x])) for j in range(p)]
    sd = [s if s > 1e-12 else 1 for s in sd]
    z = [[(v - m) / s for v, m, s in zip(row, mu, sd)] for row in x]
    t = [(v - m) / s for v, m, s in zip(target, mu, sd)]
    centres = [avg_vectors([v for v, k in zip(z, y) if k == cl]) for cl in [0, 1]]

    def dist(a, b):
        return math.fsum((v - w) ** 2 for v, w in zip(a, b))

    if model == "nearest_centroid":
        score = dist(t, centres[0]) - dist(t, centres[1])
    elif model == "nearest_taxon":
        score = min(dist(t, v) for v, k in zip(z, y) if k == 0) - min(
            dist(t, v) for v, k in zip(z, y) if k == 1
        )
    else:
        assert model == "ridge_LDA"
        res = [[v - c for v, c in zip(row, centres[cl])] for row, cl in zip(z, y)]
        cov = [
            [
                0.5 * math.fsum(row[i] * row[j] for row in res) / max(len(x) - 2, 1)
                + (0.5 if i == j else 0.0)
                for j in range(p)
            ]
            for i in range(p)
        ]
        w = linear_solve(cov, [v - c for v, c in zip(centres[1], centres[0])])
        score = math.fsum(
            (v - 0.5 * (a + b)) * weight
            for v, a, b, weight in zip(t, centres[0], centres[1], w)
        )
    return (1 if score > 1e-10 else 0 if score < -1e-10 else -1), score


def readcsv(path):
    if str(path).endswith(".gz"):
        with gzip.open(path, "rt") as f:
            return list(csv.DictReader(f))
    with path.open() as f:
        return list(csv.DictReader(f))


def main():
    root = Path(__file__).resolve().parent
    ap = argparse.ArgumentParser()
    ap.add_argument("--bundle", type=Path, default=root)
    opts = ap.parse_args()
    root = opts.bundle
    source = root / "input/rogers_original.xlsx"
    with source.open("rb") as f:
        assert (
            hashlib.file_digest(f, "md5").hexdigest()
            == "ff7726f575e0869cb8a21bd43080abd2"
        )
    assert source.stat().st_size == 54858
    r = json.loads((root / "results/results.json").read_text())
    assert r["script_sha256"] == sha(root / "analyze_metals.py") and r[
        "source_sha256"
    ] == sha(source)
    table = sheet(source, "xrf concentration data")
    headers = [table[1][i] for i in range(10)]
    raw = []
    for number, cells in sorted(table.items()):
        if number == 1 or not any(v is not None for v in cells.values()):
            continue
        row = {h: cells.get(i) for i, h in enumerate(headers)}
        row["source_row"] = number
        row["taxon"] = row["Taxon (specimen)"].strip()
        row["tissue"] = row["tissue"].strip()
        raw.append(row)
    assert len(raw) == 48
    curated = readcsv(root / "results/xrf_curated.csv")
    assert len(curated) == 48
    source_values_checked = 0
    for original, copied in zip(raw, curated):
        assert (
            original["taxon"] == copied["taxon"]
            and original["tissue"] == copied["tissue"]
            and int(copied["source_row"]) == original["source_row"]
        )
        for col in headers[2:]:
            close(original[col], float(copied[col]))
            source_values_checked += 1
    # Independently recover every geometry pair, including R4/S4 in the axis row.
    tab = sheet(source, "Melanosome measurements")
    geom = []
    taxon = None
    for col in range(1, 23, 2):
        if isinstance(tab[2].get(col), str):
            taxon = tab[2][col].strip()
        tissue = tab[3][col].strip()
        for number, cells in sorted(tab.items()):
            if number < 4:
                continue
            long, short = cells.get(col), cells.get(col + 1)
            if not isinstance(long, (int, float)) or not isinstance(
                short, (int, float)
            ):
                continue
            geom.append((taxon, tissue, number, long, short))
    cg = readcsv(root / "results/geometry_curated.csv")
    assert len(geom) == len(cg) == 656
    for expected, got in zip(geom, cg):
        taxon, tissue, number, long, short = expected
        assert (
            taxon == got["taxon"]
            and tissue == got["tissue"]
            and number == int(got["source_row"])
        )
        close(long, float(got["long_um"]))
        close(short, float(got["short_um"]))
    header = [x for x in cg if int(x["source_row"]) == 4]
    assert (
        len(header) == 1
        and header[0]["source_long_cell"] == "R4"
        and header[0]["source_short_cell"] == "S4"
    )
    assert {x[0] for x in geom if x[0].startswith("Petromyzon")} == {
        "Petromyzon marinus"
    }
    names = sorted(CLASSES)
    y = [CLASSES[n] for n in names]
    models = r["models"]
    encoded = {}
    for encoding in r["encodings"]:
        values = [
            encode(
                [row[m + " concentration"] for m in ["Fe", "Ti", "Cu", "Zn"]], encoding
            )
            for row in raw
        ]
        tissues = defaultdict(list)
        fossils = defaultdict(list)
        for row, value in zip(raw, values):
            tissues[(row["taxon"], row["tissue"])].append(value)
            fossils[row["taxon"]].append(value)
        tissue_means = {k: avg_vectors(v) for k, v in tissues.items()}
        points = {k: avg_vectors(v) for k, v in fossils.items()}
        encoded[encoding] = (values, tissue_means, points)

    def reference(encoding, scenario):
        means = encoded[encoding][1]
        return [
            avg_vectors([means[(name, t)] for t in scenario["selection"][name]])
            for name in names
        ]

    scenarios = {s["scenario"]: s for s in r["tissue_scenarios"]}
    expected_modern = {}
    expected_fossil = {}
    expected_roi = {}
    expected_drop = {}
    summaries = 0
    permutation_cases = 0
    for s in r["setting_summaries"]:
        encoding = s["encoding"]
        sid = s["scenario"]
        model = s["model"]
        key = (encoding, sid, model)
        x = reference(encoding, scenarios[sid])
        values, _, points = encoded[encoding]
        correct = 0
        for i, name in enumerate(names):
            xx = [v for j, v in enumerate(x) if j != i]
            yy = [v for j, v in enumerate(y) if j != i]
            out = prediction(xx, yy, x[i], model)
            expected_modern[key + (name,)] = out
            correct += out[0] == y[i]
        assert correct == s["modern_holdout_correct"]
        core_correct = expanded_correct = 0
        for name in r["data_grain"]["fossil_specimens"]:
            out = prediction(x, y, points[name], model)
            expected_fossil[key + (name,)] = out
            if name.startswith(("Knightia", "Tetradontiformes")):
                truth = 1
                status = "core"
            elif name.startswith("Keuppia"):
                truth = 0
                status = "core"
            elif name.startswith(("Mayomyzon", "Gilpichthys")):
                truth = 1
                status = "expanded"
            else:
                truth = -1
                status = "unknown"
            if status == "core":
                core_correct += out[0] == truth
                expanded_correct += out[0] == truth
            elif status == "expanded":
                expanded_correct += out[0] == truth
            for row, value in zip(raw, values):
                if row["taxon"] == name:
                    expected_roi[key + (name, row["source_row"])] = prediction(
                        x, y, value, model
                    )
            for i, deleted in enumerate(names):
                expected_drop[key + (name, deleted)] = prediction(
                    [v for j, v in enumerate(x) if j != i],
                    [v for j, v in enumerate(y) if j != i],
                    points[name],
                    model,
                )
        assert (
            core_correct == s["core_fossils_correct"]
            and expanded_correct == s["expanded_source_assigned_correct"]
        )
        assert s["passes_finite_core_control_gate"] == (
            correct == 4 and core_correct == 3
        )
        assert s["passes_expanded_control_gate"] == (
            correct == 4 and expanded_correct == 5
        )
        observed = correct / 4
        perms = []
        for positive in combinations(range(4), 2):
            labels = [int(i in positive) for i in range(4)]
            n = 0
            for i in range(4):
                xx = [v for j, v in enumerate(x) if j != i]
                yy = [v for j, v in enumerate(labels) if j != i]
                out = prediction(xx, yy, x[i], model)
                n += out[0] == labels[i]
                permutation_cases += 1
            perms.append(n / 4)
        assert perms == s["six_balanced_label_permutation_accuracies"]
        close(
            sum(v >= observed - 1e-12 for v in perms) / 6,
            s["exact_taxon_exchangeable_permutation_diagnostic_p"],
        )
        summaries += 1
    counts = {}
    for file, expected, kind in [
        ("modern_genus_holdouts.csv", expected_modern, "modern"),
        ("fossil_specimen_predictions.csv", expected_fossil, "fossil"),
        ("fossil_ROI_sensitivity.csv.gz", expected_roi, "ROI"),
        ("reference_deletion_sensitivity.csv.gz", expected_drop, "deletion"),
    ]:
        rows = readcsv(root / "results" / file)
        assert len(rows) == len(expected)
        for row in rows:
            key = (row["encoding"], row["scenario"], row["model"])
            if kind == "modern":
                key += (row["heldout_genus"],)
            elif kind == "fossil":
                key += (row["specimen"],)
            elif kind == "ROI":
                key += (row["specimen"], int(row["source_row"]))
            else:
                key += (row["specimen"], row["deleted_reference_genus"])
            label, score = expected[key]
            assert label == int(row["prediction_code"])
            close(score, float(row["score"]))
        counts[kind] = len(rows)
    assert (
        len(r["setting_summaries"]) == 156
        and r["all_settings_passing_core_gate"] == 0
        and r["all_settings_passing_expanded_gate"] == 0
    )
    filechecks = 0
    if (root / "repro.json").exists():
        for item in json.loads((root / "repro.json").read_text())["files"]:
            assert sha(root / item["path"]) == item["sha256"], item["path"]
            filechecks += 1
    print(
        json.dumps(
            {
                "passed": True,
                "original_workbook_MD5_checked": True,
                "XRF_source_numeric_values_checked": source_values_checked,
                "geometry_pairs_checked": len(geom),
                "numeric_header_pair_recovered": "R4/S4",
                "modern_genus_holdout_predictions_checked": counts["modern"],
                "fossil_specimen_predictions_checked": counts["fossil"],
                "fossil_ROI_predictions_checked": counts["ROI"],
                "reference_deletion_predictions_checked": counts["deletion"],
                "setting_summary_checks": summaries,
                "scalar_label_permutation_fold_checks": permutation_cases,
                "deliverable_hashes_checked": filechecks,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()

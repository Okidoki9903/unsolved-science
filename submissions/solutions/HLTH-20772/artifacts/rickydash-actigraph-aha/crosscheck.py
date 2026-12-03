"""Decode worksheet XML and directly solve the bootstrap training set for each test person."""
import argparse
import json
from pathlib import Path
import re
from xml.etree import ElementTree as ET
from zipfile import ZipFile

import numpy as np


def cells(path):
    with ZipFile(path) as book:
        shared = ["".join(s.itertext()) for s in ET.fromstring(book.read("xl/sharedStrings.xml"))]
        tree = ET.fromstring(book.read("xl/worksheets/sheet1.xml"))
    rows = []
    for row in tree.findall(".//{*}sheetData/{*}row")[1:]:
        record = {}
        for cell in row.findall("{*}c"):
            v = cell.findtext("{*}v")
            if v is not None:
                column = re.match(r"[A-Z]+", cell.attrib["r"])[0]
                record[column] = shared[int(v)] if cell.get("t") == "s" else v
        if float(record["B"]) == 2:
            rows.append([float(record[k]) for k in ["C", "G", "H", "I"]])
    return np.array(rows).T


def errors(X, y, w):
    # Explicitly give every copy of the test person zero training weight.
    test = np.flatnonzero(w)
    training = np.tile(w, (len(test), 1))
    training[np.arange(len(test)), test] = 0
    gram = np.einsum("ij,ja,jb->iab", training, X, X)
    rhs = (training * y) @ X
    beta = np.linalg.solve(gram, rhs[..., None])[..., 0]
    return y[test] - np.sum(X[test] * beta, axis=1)


def metrics(b, a, weights):
    w = weights[weights > 0]
    rmse = [np.average(e**2, weights=w)**0.5 for e in (b, a)]
    mae = [np.average(abs(e), weights=w) for e in (b, a)]
    return [rmse[0] - rmse[1], 100 * (1 - rmse[1]/rmse[0]), mae[0] - mae[1]]


def compare(key, x, z, y, result):
    w = np.ones(len(y))
    b, a = errors(x, y, w), errors(z, y, w)
    out = result[key]
    np.testing.assert_allclose(metrics(b, a, w), [out[k] for k in ("rmse_gain", "relative_rmse_gain_pct", "mae_gain")], atol=1e-9)
    for e, name in [(b, "clinical"), (a, "clinical_plus_asymmetry")]:
        expected = out[name]
        assert int(sum(abs(e) <= 5)) == expected["within_5"]
        assert int(sum(abs(e) <= 10)) == expected["within_10"]
        np.testing.assert_allclose([np.mean(e**2)**0.5, np.mean(abs(e))], [expected["rmse"], expected["mae"]], atol=1e-9)


def main(path, result):
    age, cls, y, ai = cells(path)
    # Use three category intercepts with no global intercept, changing the parametrization.
    x = np.column_stack((cls == 1, cls == 2, cls == 3, age))
    z = np.column_stack((ai, x))
    compare("heldout", x, z, y, result)
    m = age < 18
    compare("under_18_within_subset", x[m], z[m], y[m], result)
    rng = np.random.default_rng(20772)
    records = [np.flatnonzero(cls == c) for c in (1,2,3)]
    draws = []
    for _ in range(4999):
        sampled = [v[rng.integers(len(v), size=len(v))] for v in records]
        w = np.bincount(np.concatenate(sampled), minlength=len(y))
        draws.append(metrics(errors(x, y, w), errors(z, y, w), w))
    for j, k in enumerate(("rmse_gain", "relative_rmse_gain_pct", "mae_gain")):
        observed = np.percentile(np.array(draws)[:, j], [2.5, 97.5])
        np.testing.assert_allclose(observed, result["bootstrap"]["stratified_refit_95pct"][k], atol=1e-8)
    print("Reproduced full-cohort and under-18 errors, threshold counts, and all three 4,999-draw intervals.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workbook", type=Path)
    parser.add_argument("result", type=Path, nargs="?", default=Path("result.json"))
    args = parser.parse_args()
    main(args.workbook, json.loads(args.result.read_text()))

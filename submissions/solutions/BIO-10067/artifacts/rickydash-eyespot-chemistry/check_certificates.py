"""Verify every nominal concentration bound using only exact rational arithmetic and the workbook."""

import argparse
import json
from fractions import Fraction as F
from pathlib import Path
from openpyxl import load_workbook


def check(workbook, certificates):
    source = load_workbook(workbook, data_only=True, read_only=True)
    rows = {
        k: tuple(F(str(x)) for x in r[2:10:2])
        for k, r in enumerate(source["xrf concentration data"].values, 1)
        if k > 1 and r[0]
    }
    source.close()
    records = json.loads(certificates.read_text())
    for c in records:
        t = rows[c["target_sheet_row"]]
        refs = [rows[j] for j in c["reference_sheet_rows"]]
        a, b, u = [
            list(map(F, c[key]))
            for key in (
                "dual_lower_weights",
                "dual_upper_weights",
                "normalized_reference_weights",
            )
        ]
        R = F(c["ratio_R"])
        assert len(a) == len(b) == 4 and len(u) == len(refs) and min([*a, *b, *u]) >= 0
        for i in range(4):
            fitted = sum(w * v[i] for w, v in zip(u, refs))
            assert t[i] <= fitted <= R * t[i]
        for v in refs:
            assert sum((b[i] - a[i]) * v[i] / t[i] for i in range(4)) >= 0
        assert sum(b) == 1 and sum(a) == R
    assert (
        len(records)
        == len({(c["target_sheet_row"], c["reference_group"]) for c in records})
        == 36
    )
    print("Independently verified 36 sharp four-element bounds with exact fractions.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("workbook", type=Path)
    p.add_argument("certificates", type=Path)
    args = p.parse_args()
    check(args.workbook, args.certificates)

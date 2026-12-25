"""Independently reconstruct all six comparisons from the original workbook in SQLite."""

import argparse
import csv
import hashlib
import json
import math
from pathlib import Path
import sqlite3

import xlrd


def check(source, folder):
    assert (
        hashlib.sha256(source.read_bytes()).hexdigest()
        == "b403c8af63bcf39f49afc1a37a39800675deaf9415e8d38858ef36cb16f0c49e"
    )
    sheet = xlrd.open_workbook(source).sheet_by_index(0)
    indices = (0, 3, 7, 12, 11, 16, 10, 15, 9, 14)
    headers = [
        "colony",
        "time interval, min",
        "dark wk to new nest",
        "dark wk to old nest",
        "charcoal to new nest",
        "charcoal to old nest",
        "seeds to new nest",
        "seeds to old nest",
        "brood to new nest",
        "brood to old nest",
    ]
    assert [sheet.cell_value(0, j) for j in indices] == headers
    conn = sqlite3.connect(":memory:")
    conn.execute(
        "CREATE TABLE scans(col INTEGER, dt REAL, wn REAL, wo REAL, cn REAL, co REAL, sn REAL, so REAL, bn REAL, bo REAL)"
    )
    for i in range(1, sheet.nrows):
        raw = [sheet.cell_value(i, j) for j in indices]
        conn.execute(
            "INSERT INTO scans VALUES (?,?,?,?,?,?,?,?,?,?)",
            [
                v if isinstance(v, (float, int)) and math.isfinite(v) else None
                for v in raw
            ],
        )
    base = "dt>0 AND wn>=0 AND wo>=0 AND cn>=0 AND co>=0"
    filters = {
        "worker": ("1", "wn", "wo", "1"),
        "two_minutes": ("dt=2", "wn", "wo", "1"),
        "per_minute": ("1", "wn", "wo", "dt"),
        "matched_worker": ("wn+wo>0", "(cn+co)*wn/(wn+wo)", "(cn+co)*wo/(wn+wo)", "1"),
        "seeds": ("sn>=0 AND so>=0", "sn", "so", "1"),
        "brood": ("bn>=0 AND bo>=0", "bn", "bo", "1"),
    }
    reported = json.loads((folder / "results.json").read_text())
    with (folder / "colonies.csv").open(newline="") as file:
        published = {(r["mode"], int(r["colony"])): r for r in csv.DictReader(file)}
    assert sheet.nrows - 1 == reported["records"]["input_rows"]
    assert (
        conn.execute(f"SELECT COUNT(*) FROM scans WHERE {base}").fetchone()[0]
        == reported["records"]["eligible_rows"]
    )
    comparisons = 0
    for mode, (restriction, n, o, scale) in filters.items():
        query = f"""SELECT col, COUNT(*), SUM(cn/{scale}), SUM(co/{scale}),
                    SUM(({n})/{scale}), SUM(({o})/{scale}) FROM scans
                    WHERE {base} AND ({restriction}) GROUP BY col ORDER BY col"""
        diffs = []
        for col, count, cn, co, bn, bo in conn.execute(query):
            row = published[mode, col]
            assert int(row["retained_rows"]) == count
            for key, value in zip(
                ("charcoal_new", "charcoal_old", "reference_new", "reference_old"),
                (cn, co, bn, bo),
            ):
                assert math.isclose(
                    float(row[key]), value, rel_tol=1e-11, abs_tol=1e-11
                )
            if cn + co and bn + bo:
                diff = cn / (cn + co) - bn / (bn + bo)
                assert math.isclose(diff, float(row["difference"]), abs_tol=1e-12)
                diffs.append(diff)
            comparisons += 1
        stats = reported["modes"][mode]
        assert len(diffs) == stats["eligible_colonies"]
        assert math.isclose(
            math.fsum(diffs) / len(diffs), stats["paired_difference"], abs_tol=1e-12
        )
        assert sum(d > 0 for d in diffs) == stats["positive_colonies"]
    conn.close()
    print(
        f"SQLite reproduced {comparisons} colony/comparison count rows and all six mean differences."
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("folder", type=Path)
    args = p.parse_args()
    check(args.source, args.folder)

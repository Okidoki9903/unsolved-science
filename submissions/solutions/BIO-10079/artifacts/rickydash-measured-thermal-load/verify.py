"""Re-read both files with Calamine, check rational witnesses, and solve independent LPs."""

import csv
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path
import sqlite3
import sys

import numpy as np
from python_calamine import CalamineWorkbook
from scipy.optimize import linprog


def original(path, sheet):
    w = CalamineWorkbook.from_path(str(path))
    t = w.get_sheet_by_index(sheet).to_python()
    w.close()
    return [
        {str(k).strip().lower(): v for k, v in zip(t[0], r, strict=True)}
        for r in t[1:]
        if r[0] != ""
    ]


def load(src):
    unit = lambda v: F(str(v).strip())
    costa = []
    for r in original(next(src.glob("*.xlsx")), 0):
        if r["la"] in ("", "NA", None):
            continue
        y1 = unit(r["leaftemp1"]) - unit(r["airtemp"])
        y2 = unit(r["leaftemp2"]) - unit(r["airtemp"])
        costa.append(
            (str(r["leaf"]), str(r["plant"]), unit(r["la"]), (y1 + y2) / 2, y1, y2)
        )
    urban = []
    for r in original(next(src.glob("*.xls")), 1):
        peak = unit(r["tleafmax"])
        city = r["city"].strip()
        urban.append(
            (
                r["species"].strip() + " @ " + city,
                city + " / " + r["leafhabit"].strip(),
                unit(r["la"]),
                peak,
                peak - unit(r["tcrit"]),
            )
        )
    return {
        key: [(r[0], r[1], r[2], r[col]) for r in arr]
        for key, arr, col in [
            ("costa_thermal_excess", costa, 3),
            ("costa_lower_reading", costa, 4),
            ("costa_upper_reading", costa, 5),
            ("urban_maximum", urban, 3),
            ("urban_thermal_risk", urban, 4),
        ]
    }


def optimum(records):
    blocks = sorted({r[1] for r in records})
    areas = sorted({r[2] for r in records})
    width = len(areas) + len(blocks) + 1
    rows = []
    rhs = []
    for _, b, a, y in records:
        v = np.zeros(width)
        v[len(areas) + blocks.index(b)] = v[areas.index(a)] = 1.0
        for sign in (1.0, -1.0):
            row = sign * v
            row[-1] = -1
            rows.append(row)
            rhs.append(sign * float(y))
    for j in range(len(areas) - 1):
        row = np.zeros(width)
        row[j] = 1.0
        row[j + 1] = -1.0
        rows.append(row)
        rhs.append(0.0)
    obj = np.zeros(width)
    obj[-1] = 1
    fit = linprog(
        obj,
        A_ub=rows,
        b_ub=rhs,
        bounds=[(None, None)] * (width - 1) + [(0, None)],
        method="highs",
    )
    assert fit.success
    return fit.fun


def verify_certificate(records, cert):
    values = {F(r["area_cm2"]): F(r["value"]) for r in cert["curve"]}
    ordered = sorted(values)
    assert all(values[a] <= values[b] for a, b in zip(ordered, ordered[1:]))
    positions = {b: F(v) for b, v in cert["offsets"].items()}
    tol = F(cert["sharp_error_fraction"])
    assert max(abs(values[a] + positions[b] - y) for _, b, a, y in records) == tol
    byid = {n: (b, a, y) for n, b, a, y in records}
    cycle = cert["cycle"]
    total = F(0)
    slope = 0
    for j, z in enumerate(cycle):
        assert z["end"] == cycle[(j + 1) % len(cycle)]["start"]
        c = F(z["constant"])
        m = z["error_coefficient"]
        if z["kind"] == "monotonicity":
            assert c == m == 0
            assert F(z["start"].removeprefix("area ")) > F(
                z["end"].removeprefix("area ")
            )
        else:
            b, a, y = byid[z["record"]]
            ea = "area " + str(a)
            eb = "offset " + b
            if z["kind"] == "upper":
                assert (z["start"], z["end"], c, m) == (eb, ea, y, 1)
            else:
                assert z["kind"] == "lower" and (z["start"], z["end"], c, m) == (
                    ea,
                    eb,
                    -y,
                    1,
                )
        total += c
        slope += m
    assert slope and -total / slope == tol


def main(src, dest):
    data = load(src)
    out = json.loads((dest / "summary.json").read_text())["outcomes"]
    cert = json.loads((dest / "sharp-certificates.json").read_text())
    db = sqlite3.connect(":memory:")
    db.execute("create table obs(name text, block text, area real, y real)")
    checks = 0
    paircount = 0
    for name, rows in data.items():
        verify_certificate(rows, cert[name])
        assert (
            abs(
                optimum(rows)
                - out[name]["best_shared_monotone_plus_block_intercepts_C"]
            )
            < 1e-8
        )
        db.execute("delete from obs")
        db.executemany(
            "insert into obs values(?,?,?,?)",
            [(n, b, float(a), float(y)) for n, b, a, y in rows],
        )
        pos, neg, tie = db.execute(
            "select sum(b.y>a.y),sum(b.y<a.y),sum(b.y=a.y) from obs a join obs b on a.block=b.block and a.area<b.area"
        ).fetchone()
        published = out[name]["all_pairs"]
        assert [pos, neg, tie] == [
            published[k] for k in ["higher", "lower", "tied_temperature"]
        ]
        checks += 1
        paircount += pos + neg + tie
    with (dest / "cluster-deletions.csv").open() as f:
        for row in csv.DictReader(f):
            raw = data[row["endpoint"]]
            drop = row["omitted"]
            keep = [
                r
                for r in raw
                if (
                    r[1]
                    if row["endpoint"].startswith("costa")
                    else r[1].split(" / ")[0]
                )
                != drop
            ]
            assert abs(optimum(keep) - float(F(row["error_fraction"]))) < 1e-8
            checks += 1
    receipt = {
        "independent_workbook_engine": "Calamine",
        "exact_witnesses_verified": len(cert),
        "independent_linear_programs": checks,
        "endpoint_pair_comparisons_recounted_in_SQL": paircount,
    }
    (dest / "verification.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(receipt)


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))

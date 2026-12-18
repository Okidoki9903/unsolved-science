"""Independent OOXML, dense assignment and cumulative-count replay."""

import argparse
from collections import Counter
from decimal import Decimal
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import xml.etree.ElementTree as ET
import zipfile

import numpy as np
from scipy.optimize import linear_sum_assignment


SHA = "c3fb19aed296d3515055f18efe2aff54d2d3f3eb7fa0a0636bb248e5bb9f55e0"
UNIT = 100_000
WINDOWS = ("0", "5", "10", "15", "30", "60", "unrestricted")
BLOCKS = {
    "Fig. 5": [("A", "B", "D"), ("H", "I", "K"), ("O", "P", "R"), ("Z", "AA", "AC")],
    "Fig. 6": [("A", "B", "D"), ("L", "M", "O"), ("W", "X", "Z")],
}


def read_xml(path):
    panels, rounding = {}, [Decimal(0), Decimal(0)]
    with zipfile.ZipFile(path) as z:
        strings = ["".join(si.itertext()) for si in ET.fromstring(z.read("xl/sharedStrings.xml"))]
        book = ET.fromstring(z.read("xl/workbook.xml"))
        rels = ET.fromstring(z.read("xl/_rels/workbook.xml.rels"))
        targets = {r.get("Id"): r.get("Target") for r in rels}
        style = ET.fromstring(z.read("xl/styles.xml"))
        formats = [int(x.get("numFmtId")) for x in style.find("{*}cellXfs")]
        custom = {int(x.get("numFmtId")): x.get("formatCode") for x in style.findall("{*}numFmts/{*}numFmt")}
        for sheet in book.findall("{*}sheets/{*}sheet"):
            name = sheet.get("name")
            if name not in BLOCKS:
                continue
            rel = sheet.get("{http://schemas.openxmlformats.org/officeDocument/2006/relationships}id")
            target = targets[rel]
            target = target.lstrip("/") if target.startswith("/") else "xl/" + target
            table = []
            for row in ET.fromstring(z.read(target)).findall("{*}sheetData/{*}row"):
                cells = {}
                for c in row:
                    v = c.findtext("{*}v")
                    if v is None:
                        continue
                    value = strings[int(v)] if c.get("t") == "s" else Decimal(v)
                    col = re.sub(r"[0-9]", "", c.get("r"))
                    cells[col] = (value, formats[int(c.get("s", "0"))])
                table.append((int(row.get("r")), cells))
            for clock, a, b in BLOCKS[name]:
                panel = table[0][1][clock][0]
                assert [table[1][1][k][0] for k in (clock, a, b)] == [
                    "Time (Hr)", "Sweat Glucose (mg/dL)", "CGM Glucose (mg/dL)"
                ]
                observations, missing = [], 0
                for index, row in table[2:]:
                    if clock not in row:
                        assert a not in row and b not in row
                        continue
                    assert a in row
                    if b not in row:
                        missing += 1
                        continue
                    value, fmt = row[clock]
                    assert fmt == 20 or custom.get(fmt) == "h:mm"
                    raw_time = value * 1440  # Excel time serials are fractions of a day
                    minute = round(raw_time)
                    rounding[0] = max(rounding[0], abs(raw_time - minute))
                    glucose = []
                    for col in (a, b):
                        raw = row[col][0]
                        converted = round(raw * UNIT)
                        rounding[1] = max(rounding[1], abs(raw - Decimal(converted) / UNIT))
                        glucose.append(converted)
                    observations.append((index, minute, *glucose))
                panels[panel] = ("T1D" if name == "Fig. 5" else "healthy", missing, observations)
    assert rounding[0] < Decimal("1e-12") and rounding[1] < Decimal("1e-12")
    return panels, rounding


def dense(data, horizon):
    _, clock, a, b = np.asarray(data, dtype=np.int64).T
    lag = np.abs(clock[:, None] - clock)
    costs = np.abs(a[:, None] - b)
    allowed = lag <= horizon
    # The identity assignment bounds the optimum. Any forbidden edge alone
    # then costs more than an entire feasible assignment.
    forbidden = int(np.trace(costs)) + 1
    i, j = linear_sum_assignment(np.where(allowed, costs, forbidden))
    assert len(i) == len(data) and np.all(allowed[i, j])
    return int(costs[i, j].sum()), int(allowed.sum()), int((allowed.sum(axis=1) > 1).sum())


def integrated_cdf(data):
    delta = Counter(r[2] for r in data)
    delta.subtract(r[3] for r in data)
    balance = total = 0
    last = min(delta)
    for x in sorted(delta):
        total += (x - last) * abs(balance)
        balance += delta[x]
        last = x
    assert balance == 0
    return total


def check_panel(record, stats, person, missing):
    cells = record
    assert stats["pairs"] == len(cells) and stats["ring_only_rows"] == missing
    assert stats["participant"] == person
    times = [r[1] for r in cells]
    assert times == sorted(set(times))
    assert stats["first_and_last_minute_of_day"] == [min(times), max(times)]
    assert stats["successive_gaps_minutes"] == dict(Counter(str(b-a) for a,b in zip(times,times[1:])))
    values = {}
    for h in WINDOWS[:-1]:
        optimum, edges, mobile = dense(cells, int(h))
        assert optimum == stats["bounded_sum_units"][h] and edges == stats["allowed_edges"][h]
        if h == "15":
            assert mobile == stats["rows_with_an_alternative_at_15_min"]
        values[h] = Fraction(optimum, len(cells) * UNIT)
    any_cost = integrated_cdf(cells)
    assert any_cost == stats["unrestricted_sum_units"]
    horizon = stats["least_radius_for_unrestricted_minutes"]
    assert dense(cells, horizon)[0] == any_cost
    assert horizon == 0 or dense(cells, horizon - 1)[0] > any_cost
    values["unrestricted"] = Fraction(any_cost, len(cells) * UNIT)
    return values


def aggregate(groups, metrics):
    output = {}
    for person in ("T1D", "healthy"):
        selected = [metrics[name] for name, label in groups.items() if label == person]
        output[person] = {k: sum(row[k] for row in selected) / len(selected) for k in WINDOWS}
    output["equal_participant"] = {
        k: (output["T1D"][k] + output["healthy"][k]) / 2 for k in WINDOWS
    }
    return output


def check_summary(groups, metrics, claimed):
    calculated = aggregate(groups, metrics)
    for person, values in calculated.items():
        assert {k: round(float(v),9) for k,v in values.items()} == claimed[person]["mean_absolute_difference_mg_dl"]
        fractions = {k: round(float(v / values["0"]),9) for k,v in values.items()}
        assert fractions == claimed[person]["fraction_of_synchronous"]


def check_continuous_range(report, panels, groups, metrics):
    panel = "Fig. 5b"
    original = panels[panel][2]
    assert [(r[0], r[1], r[3]) for r in original if r[3] < 40*UNIT] == [(16, 780, 6*UNIT)]
    low, high = report["replacement_band_mg_dl"]
    assert (low, high) == (40, 400)
    knots = {low*UNIT, high*UNIT}
    for row, _, x, y in original:
        knots.add(x)
        if row != 16:
            knots.add(y)
    knots = sorted(k for k in knots if low*UNIT <= k <= high*UNIT)
    assert len(knots) == report["breakpoints_checked"]
    # Add a point in every interval to the independent replay as well.
    points = knots + [(a+b)//2 for a,b in zip(knots,knots[1:])]
    fractions = {"15": [], "unrestricted": []}
    for candidate in points:
        data = [(r,t,x,candidate if r == 16 else y) for r,t,x,y in original]
        replacement = dict(metrics[panel])
        for key in ("0","15","unrestricted"):
            cost = integrated_cdf(data) if key == "unrestricted" else dense(data,int(key))[0]
            replacement[key] = Fraction(cost, len(data)*UNIT)
        vals = aggregate(groups, {**metrics, panel: replacement})["equal_participant"]
        for key in fractions:
            fractions[key].append(vals[key] / vals["0"])
    for key, vals in fractions.items():
        assert [round(float(min(vals)),9), round(float(max(vals)),9)] == report["fraction_ranges"][key]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workbook", type=Path)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    expected = json.loads(args.report.read_text())
    with args.workbook.open("rb") as f:
        assert hashlib.file_digest(f,"sha256").hexdigest() == SHA == expected["source_sha256"]
    panels, rounding = read_xml(args.workbook)
    assert len(panels) == len(expected["panels"]) == 7
    assert sum(len(v[2]) for v in panels.values()) == expected["paired_rows"] == 234
    assert sum(v[1] for v in panels.values()) == expected["ring_only_rows"] == 229
    assert len({r[1:] for _,_,rows in panels.values() for r in rows}) == 234
    metrics, groups = {}, {}
    for name, (person, missing, data) in panels.items():
        metrics[name] = check_panel(data, expected["panels"][name], person, missing)
        groups[name] = person
    check_summary(groups, metrics, expected["summary"])
    check_continuous_range(expected["vary_Fig5_R16"], panels, groups, metrics)
    name = "Fig. 5b"
    person, missing, data = panels[name]
    trimmed = [r for r in data if r[0] != 16]
    omitted = expected["omit_Fig5_R16"]
    metrics[name] = check_panel(trimmed, omitted["recomputed_panel"], person, missing)
    check_summary(groups, metrics, omitted["summary"])
    print(f"Verified 234 distinct clock/ring/CGM triples, 7 sessions, 2 people and both R16 sensitivities.")
    print(f"Max underlying XML deviations from the working grid: {rounding[0]} minute, {rounding[1]} mg/dL.")


if __name__ == "__main__":
    main()

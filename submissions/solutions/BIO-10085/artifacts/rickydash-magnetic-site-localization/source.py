"""Parse the publisher CSV and cross-check the analysis columns against its workbook."""

import csv
from pathlib import Path
import re
import numpy as np
from openpyxl import load_workbook


def coordinate(value):
    return float(re.search(r"[-+]?[0-9]+(?:\.[0-9]+)?", str(value)).group())


def read(source):
    source = Path(source)
    with (source / "fields.csv").open(encoding="cp1252", newline="") as stream:
        csv_rows = list(csv.reader(stream))
    wb = load_workbook(source / "fields.xlsx", read_only=True, data_only=True)
    sheet = list(wb.active.values)
    wb.close()
    sites = []
    rows = []
    for rowno, (r, x) in enumerate(zip(csv_rows, sheet, strict=True), 1):
        if not r or not r[0].isdigit():
            continue
        year = int(r[0])
        assert year == x[0] and 2004 <= year <= 2018
        if year == 2004:
            name = r[2] or r[1]
            assert name == (x[2] or x[1])
            lat, lon = map(coordinate, r[3:5])
            assert (lat, lon) == (coordinate(x[3]), coordinate(x[4]))
            # UNESCO lists Contepec/Cerro Altamirano at W100°07′51″.
            if name == "Contepec":
                assert lon == 100.13
                lon = -lon
            assert 19 < lat < 20 and -101 < lon < -99
            sites.append(dict(site=name, latitude=lat, longitude=lon))
        hectares = float(r[5])
        assert hectares == x[5]
        hz = [int(r[k].replace(",", "")) for k in [10, 11]]
        assert hz == list(x[10:12])
        f = int(r[12].replace(",", ""))
        i = float(r[9])
        d = float(r[8])
        assert (f, i, d) == (x[12], x[9], x[8])
        rows.append(
            dict(
                site=sites[-1]["site"],
                index=len(sites) - 1,
                year=year,
                hectares=hectares,
                H=hz[0],
                Z=hz[1],
                F=f,
                I=i,
                D=d,
                source_row=rowno,
            )
        )
    assert len(sites) == 12 and len({s["site"] for s in sites}) == 12
    assert {(r["index"], r["year"]) for r in rows} == {
        (i, y) for i in range(12) for y in range(2004, 2019)
    } and len(rows) == 180
    assert sum(r["hectares"] > 0 for r in rows) == 129
    return sites, rows


def unit_vectors(sites):
    lat, lon = np.radians([[s["latitude"], s["longitude"]] for s in sites]).T
    return np.column_stack(
        (np.cos(lat) * np.cos(lon), np.cos(lat) * np.sin(lon), np.sin(lat))
    )


def geo_distances(p, points):
    return 6371.0088 * np.arctan2(
        np.linalg.norm(np.cross(points, p), axis=-1), points @ p
    )

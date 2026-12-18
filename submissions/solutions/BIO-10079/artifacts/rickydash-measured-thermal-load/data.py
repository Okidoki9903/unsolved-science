"""Authenticate archived workbooks and convert original reported values to rational numbers."""

from datetime import datetime, time
from fractions import Fraction as F
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import sys
from urllib.request import urlopen
from zipfile import ZipFile
import openpyxl
import xlrd


def fetch(dest):
    dest.mkdir(parents=True, exist_ok=True)
    for site in ("costa", "cities"):
        meta = json.loads(Path(__file__).with_name(site + "-metadata.json").read_text())
        for key in ["version_link", "files"]:
            assert key in meta
        files = meta["files"]

        def current(f):
            p = dest / (site + "-" + f["name"])
            return (
                p.is_file() and sha256(p.read_bytes()).hexdigest() == f["dryad_digest"]
            )

        if all(current(f) for f in files):
            continue
        with urlopen(
            "https://datadryad.org" + meta["version_link"] + "/download", timeout=90
        ) as stream:
            packed = stream.read()
        with ZipFile(BytesIO(packed)) as archive:
            for f in files:
                value = archive.read(f["name"])
                if sha256(value).hexdigest() != f["dryad_digest"]:
                    raise ValueError(f["name"])
                (dest / (site + "-" + f["name"])).write_bytes(value)


def rational(x):
    return F(str(x).strip())


def minutes(t):
    if isinstance(t, (datetime, time)):
        return t.hour * 60 + t.minute
    if isinstance(t, (float, int)):
        return round(float(t) * 1440)
    h, m = map(int, str(t).split(":")[:2])
    return h * 60 + m


def read(source):
    for site in ("costa", "cities"):
        meta = json.loads(Path(__file__).with_name(site + "-metadata.json").read_text())
        for f in meta["files"]:
            p = source / (site + "-" + f["name"])
            if sha256(p.read_bytes()).hexdigest() != f["dryad_digest"]:
                raise ValueError(p.name)
    p = next(source.glob("costa-*.xlsx"))
    book = openpyxl.load_workbook(p, read_only=True, data_only=True)
    sheet = book.worksheets[0]
    table = iter(sheet.values)
    head = next(table)
    rows = [dict(zip(head, r, strict=True)) for r in table if r[0] is not None]
    book.close()
    costa = []
    missing = []
    for r in rows:
        if r["LA"] in (None, "NA", ""):
            missing.append(r["leaf"])
            continue
        low = rational(r["leaftemp1"]) - rational(r["airtemp"])
        top = rational(r["leaftemp2"]) - rational(r["airtemp"])
        excess = (low + top) / 2
        costa.append(
            {
                "id": r["leaf"],
                "block": str(r["plant"]).strip(),
                "site": str(r["elevation"]),
                "area": rational(r["LA"]),
                "excess": excess,
                "lower_reading": low,
                "upper_reading": top,
                "minute": minutes(r["time"]),
                "published_excess": rational(r["deltatemp"]),
            }
        )
    p = next(source.glob("cities-*.xls"))
    sh = xlrd.open_workbook(p).sheet_by_name("RawData")
    head = [str(c).strip() for c in sh.row_values(0)]
    city = []
    for i in range(1, sh.nrows):
        r = dict(zip(head, sh.row_values(i), strict=True))
        s = r["Species"].strip()
        c = r["City"].strip()
        hot = rational(r["Tleafmax"])
        critical = rational(r["Tcrit"])
        city.append(
            {
                "id": s + " @ " + c,
                "site": c,
                "block": c + " / " + r["Leafhabit"].strip(),
                "area": rational(r["LA"]),
                "maximum": hot,
                "risk": hot - critical,
                "published_risk": -rational(r["TSMcrit"]),
            }
        )
    return costa, city, missing


if __name__ == "__main__":
    fetch(Path(sys.argv[1]))

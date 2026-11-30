#!/usr/bin/env python3
"""Build the HLTH-20032 benchmark snapshot from the WHO Mortality Database raw files.

Python 3.10+, standard library only.

    python build_snapshot.py <dir with morticd10_part1..6.zip, mort_pop.zip, mort_country_codes.zip> <wb_female_pop.json> <out.csv>

Source: WHO Mortality Database, raw ICD-10 files
  https://www.who.int/data/data-collection-tools/who-mortality-database
  (files morticd10_part1..6.zip, mort_pop.zip, mort_country_codes.zip)

Population: for every country that matches a World Bank code, the World Bank female population by
5-year age group (SP.POP.0004.FE ... SP.POP.80UP.FE, UN WPP based; fetch_wb_pop.py) is used for ALL its
years, so one series never mixes population sources. Countries without a World Bank match (overseas
departments, Taiwan, former states, UK constituent countries) use the WHO population file (mort_pop.zip).
The WHO file alone lacks recent populations for many large countries (Brazil, Mexico, Colombia, USA ...).

Output: one row per (country, site, year), women only, national level only, ICD-10 years only:
  country, country_name, iso3, site, year, deaths, pop, pop_source, asr
where asr = age-standardised death rate per 100,000 women, WHO World Standard Population (2000-2025),
computed on the coarsest age bands shared by the deaths row and the population row; deaths of
unknown age are redistributed proportionally over known ages.

Sites (female, ICD-10):
  breast  C50          (condensed list 101: 1036)
  cervix  C53          (101: 1037)
  uterus  C54-C55      (101: 1038)
  ovary   C56          (101: 1039)
Rows are kept only if a population row exists for the same country and year and the death row
uses an ICD-10 list (101, 103, 104, 10M).
"""
from __future__ import annotations

import collections
import csv
import hashlib
import io
import pathlib
import sys
import zipfile

SITES = {"breast": ("C50",), "cervix": ("C53",), "uterus": ("C54", "C55"), "ovary": ("C56",)}
LIST101 = {"1036": "breast", "1037": "cervix", "1038": "uterus", "1039": "ovary"}

# Column k (Deaths{k} / Pop{k}, k = 2..25) starts at this age; 26 = unknown age.
START = {2: 0, 3: 1, 4: 2, 5: 3, 6: 4}
for k in range(7, 26):
    START[k] = 5 * (k - 6)          # 7 -> 5, 8 -> 10, ..., 25 -> 95

# WHO World Standard Population 2000-2025 (Ahmad et al. 2001), per 100,000, 5-year groups, 100+ folded into 95+.
WHO_STD = {0: 8860, 5: 8690, 10: 8600, 15: 8470, 20: 8220, 25: 7930, 30: 7610, 35: 7150, 40: 6590, 45: 6040,
           50: 5370, 55: 4550, 60: 3720, 65: 2960, 70: 2210, 75: 1520, 80: 910, 85: 440, 90: 150, 95: 45}
STD_TOTAL = sum(WHO_STD.values())


import json
import re
import unicodedata

WB_MANUAL = {"Cape Verde": "CPV", "Congo": "COG", "Egypt": "EGY", "Gambia": "GMB", "Libyan Arab Jamahiriya": "LBY",
             "Somalia": "SOM", "United Republic of Tanzania": "TZA", "Democratic Republic of the Congo": "COD",
             "Bahamas": "BHS", "Puerto Rico": "PRI", "Saint Kitts and Nevis": "KNA", "Saint Lucia": "LCA",
             "Saint Vincent and Grenadines": "VCT", "United States of America": "USA", "Virgin Islands (USA)": "VIR",
             "Venezuela": "VEN", "Democratic Peoples's Republic of Korea": "PRK", "Hong Kong SAR": "HKG",
             "Iran (Islamic Republic of)": "IRN", "Lao People's Democratic Republic": "LAO", "Macau": "MAC",
             "Occupied Palestinian Territory": "PSE", "Republic of Korea": "KOR", "Turkey": "TUR", "Yemen": "YEM",
             "Czech Republic": "CZE", "Kyrgyzstan": "KGZ", "Republic of Moldova": "MDA", "Slovakia": "SVK",
             "Micronesia (Federated States of)": "FSM"}


def _norm(s: str) -> str:
    return re.sub(r"[^a-z]", "", unicodedata.normalize("NFKD", s.lower()).encode("ascii", "ignore").decode())


def wb_pop_row(wb: dict, iso: str, year: int) -> dict | None:
    y = wb.get(iso, {}).get("years", {}).get(str(year))
    if not y or len(y) != 17:
        return None
    return {"Pop1": str(sum(y.values())), **{f"Pop{6 + int(a) // 5 if int(a) else 2}": str(v) for a, v in y.items()}}


def std_weight(lo: int, hi: int | None) -> float:
    """Share of the standard population in the age band [lo, hi) (hi None = open-ended); lo, hi multiples of 5."""
    return sum(v for a, v in WHO_STD.items() if a >= lo and (hi is None or a < hi)) / STD_TOTAL


def bands(row: dict, prefix: str) -> dict[int, float] | None:
    """{start_age: value} for the non-empty columns 2..25 (each band runs to the next start)."""
    out = {}
    for k in range(2, 26):
        v = row.get(f"{prefix}{k}", "")
        if v not in ("", None):
            out[START[k]] = out.get(START[k], 0.0) + float(v)
    return out or None


def _fold_under5(b: dict[int, float]) -> dict[int, float]:
    out: dict[int, float] = collections.defaultdict(float)
    for k, v in b.items():
        out[0 if k < 5 else k] += v
    return dict(out)


def asr(dbands: dict[int, float], unknown: float, pbands: dict[int, float]) -> float | None:
    # ages 1-4 are merged into the 0-4 band (no standard weight below 5-year resolution needed)
    dbands = _fold_under5(dbands)
    pbands = _fold_under5(pbands)
    starts = sorted(set(dbands) & set(pbands))
    if not starts or starts[0] != 0:
        return None
    # coarsen: every deaths/pop start not in the common set is merged into the previous common start
    def merge(b: dict[int, float]) -> dict[int, float]:
        m: dict[int, float] = collections.defaultdict(float)
        for s, v in b.items():
            m[max(c for c in starts if c <= s)] += v
        return m
    d, p = merge(dbands), merge(pbands)
    known = sum(d.values())
    scale = (known + unknown) / known if known > 0 else 1.0
    total = 0.0
    for i, s in enumerate(starts):
        hi = starts[i + 1] if i + 1 < len(starts) else None
        if p[s] <= 0:
            if d[s] > 0:
                return None
            continue
        total += d[s] * scale / p[s] * std_weight(s, hi)
    return total * 100_000


def read_csv_from_zip(path: pathlib.Path):
    z = zipfile.ZipFile(path)
    with z.open(z.namelist()[0]) as h:
        yield from csv.DictReader(io.TextIOWrapper(h, encoding="latin-1"))


def site_of(lst: str, cause: str) -> tuple[str, str, int] | None:
    """(site, 3-character prefix, code length) for a death row, or None."""
    if lst == "101":
        s = LIST101.get(cause)
        return (s, cause, 0) if s else None
    if lst in ("103", "104", "10M"):
        for s, prefs in SITES.items():
            if cause[:3] in prefs:
                return (s, cause[:3], len(cause))
    return None


def main() -> int:
    src, out = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[3])
    wb = json.loads(pathlib.Path(sys.argv[2]).read_text(encoding="utf-8"))
    names = {r["country"]: r["name"] for r in read_csv_from_zip(src / "mort_country_codes.zip")}
    wb_by_name = {_norm(v["name"]): k for k, v in wb.items()}
    iso_of = {c: WB_MANUAL.get(n) or wb_by_name.get(_norm(n), "") for c, n in names.items()}
    pop = {}
    for r in read_csv_from_zip(src / "mort_pop.zip"):
        if r["Sex"] == "2" and not r["Admin1"] and not r["SubDiv"]:
            pop[(r["Country"], int(r["Year"]))] = r
    # (country, year, site) -> {codelen: {"bands": {...}, "unknown": x, "total": t, "list": l}}
    acc: dict = {}
    for i in range(1, 7):
        for r in read_csv_from_zip(src / f"morticd10_part{i}.zip"):
            if r["Sex"] != "2" or r["Admin1"] or r["SubDiv"]:
                continue
            hit = site_of(r["List"], r["Cause"])
            if not hit:
                continue
            site, prefix, clen = hit
            key = (r["Country"], int(r["Year"]), site)
            slot = acc.setdefault(key, {}).setdefault((r["List"], prefix, clen), {"bands": collections.defaultdict(float), "fmt": set(),
                                                                          "unknown": 0.0, "total": 0.0})
            b = bands(r, "Deaths") or {}
            # a code row's age bands follow its own Frmat; keep per-format sums separate
            slot["fmt"].add(r["Frmat"])
            for s, v in b.items():
                slot["bands"][s] += v
            slot["unknown"] += float(r.get("Deaths26") or 0)
            slot["total"] += float(r["Deaths1"] or 0)
    rows, skipped = [], collections.Counter()
    for (c, y, site), slots in sorted(acc.items()):
        # One ICD list per country-year-site (prefer 104 > 10M > 103 > 101). Within that list, each
        # 3-character prefix uses its 4-character rows when present, else its 3-character row, so a
        # 3-character subtotal is never added to its own detail rows.
        lists = {k[0] for k in slots}
        lst = min(lists, key=lambda l: {"104": 0, "10M": 1, "103": 2, "101": 3}[l])
        chosen = []
        for prefix in sorted({k[1] for k in slots if k[0] == lst}):
            lens = sorted((k[2] for k in slots if k[0] == lst and k[1] == prefix), reverse=True)
            chosen.append(slots[(lst, prefix, lens[0])])
        fmts = set().union(*(x["fmt"] for x in chosen))
        if len(fmts) != 1:
            skipped["mixed_age_formats"] += 1
            continue
        slot = {"bands": collections.defaultdict(float), "unknown": 0.0, "total": 0.0}
        for x in chosen:
            for k2, v in x["bands"].items():
                slot["bands"][k2] += v
            slot["unknown"] += x["unknown"]
            slot["total"] += x["total"]
        iso = iso_of.get(c, "")
        p = wb_pop_row(wb, iso, y) if iso else pop.get((c, y))
        if p is None:
            skipped["no_population"] += 1
            continue
        pb = bands(p, "Pop")
        val = asr(dict(slot["bands"]), slot["unknown"], pb or {}) if pb else None
        if val is None:
            skipped["no_common_age_bands"] += 1
            continue
        rows.append({"country": c, "country_name": names.get(c, ""), "site": site, "year": y,
                     "iso3": iso, "deaths": int(round(slot["total"])), "pop": int(float(p["Pop1"] or 0)),
                     "pop_source": "worldbank" if iso else "who", "asr": f"{val:.4f}"})
    with out.open("w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
    print(f"rows {len(rows)}, skipped {dict(skipped)}")
    digest = hashlib.sha256(out.read_bytes().replace(b"\r\n", b"\n")).hexdigest()   # no backslash in f-string (3.10)
    print(f"sha256 {digest}  (CRLF normalised to LF)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
